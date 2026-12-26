import Langlands.Endoscopy.GenericIntertwining.LeviExpansion
import Langlands.Endoscopy.GenericIntertwining.RemovableTests

/-! # A fixed compact picture for a line of induced representations -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

open CompactTesting

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {π : ℂ → Representation ℂ M V} {P Q : LeviParabolic M}

/-- Hypotheses identifying each fiber with the fiber at zero by restriction
to `K`. The trivialization is constructed from these properties. -/
structure FlatPicture (P : LeviParabolic M) (K : Subgroup G)
    (π : ℂ → Representation ℂ M V) : Prop where
  iwasawa : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val
  extensions : P.HasFlatExtensions K π

namespace FlatPicture

variable (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)

/-- Transport a section from `s` to `t` with its compact restriction fixed. -/
def move (_ : P.FlatPicture K π) (s t : ℂ) :
    P.toParabolic.sections (π s) →ₗ[ℂ] P.toParabolic.sections (π t) :=
  (P.toParabolic.restrictTo K (π t)).leftInverse.comp (P.toParabolic.restrictTo K (π s))

theorem move_flat {f : ∀ z, P.toParabolic.sections (π z)} (hf : P.Flat K π f) (s t : ℂ) :
    X.move s t (f s) = f t := by
  have h : P.toParabolic.restrictTo K (π s) (f s) = P.toParabolic.restrictTo K (π t) (f t) :=
    funext fun k => hf s t _ k.property
  rw [move, LinearMap.comp_apply, h]
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (P.toParabolic.restrictTo_injective K X.iwasawa _)) _

theorem move_move (s t : ℂ) (f : P.toParabolic.sections (π s)) :
    X.move t s (X.move s t f) = f := by
  obtain ⟨g, hg, rfl⟩ := X.extensions s f
  rw [X.move_flat hg, X.move_flat hg]

/-- The linear identification with the section space at zero. -/
def fiber (z : ℂ) : P.toParabolic.sections (π 0) ≃ₗ[ℂ] P.toParabolic.sections (π z) where
  toFun := X.move 0 z
  invFun := X.move z 0
  left_inv := X.move_move 0 z
  right_inv := X.move_move z 0
  map_add' := map_add _
  map_smul' := map_smul _

theorem flat (f : P.toParabolic.sections (π 0)) : P.Flat K π (fun z => X.fiber z f) := by
  obtain ⟨g, hg, rfl⟩ := X.extensions 0 f
  intro s t k hk
  change P.toParabolic.eval (π s) (X.move 0 s (g 0)) k =
    P.toParabolic.eval (π t) (X.move 0 t (g 0)) k
  rw [X.move_flat hg, X.move_flat hg]
  exact hg s t k hk

theorem fiber_apply {f : ∀ z, P.toParabolic.sections (π z)} (hf : P.Flat K π f) (z : ℂ) :
    X.fiber z (f 0) = f z := X.move_flat hf _ _

theorem symm_apply {f : ∀ z, P.toParabolic.sections (π z)} (hf : P.Flat K π f) (z : ℂ) :
    (X.fiber z).symm (f z) = f 0 := X.move_flat hf _ _

/-- The induced action expressed on the fiber at zero. -/
def action (g : G) (z : ℂ) : Module.End ℂ (P.toParabolic.sections (π 0)) :=
  (X.fiber z).symm.toLinearMap.comp ((P.toParabolic.ind (π z) g).comp (X.fiber z).toLinearMap)

/-- The right action varies regularly on each vector of the compact model. -/
def RegularAction (X : P.FlatPicture K π) : Prop :=
  ∀ g f, Regular (fun z => X.action g z f)

variable (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))

/-- Express an intertwiner on the two fixed fibers. -/
def operator (z : ℂ) :
    P.toParabolic.sections (π 0) →ₗ[ℂ] Q.toParabolic.sections (π 0) :=
  (Y.fiber z).symm.toLinearMap.comp ((J z).toLinearMap.comp (X.fiber z).toLinearMap)

theorem equivariant (g : G) (z : ℂ) (f : P.toParabolic.sections (π 0)) :
    X.operator Y J z (X.action g z f) = Y.action g z (X.operator Y J z f) := by
  simp only [operator, action, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact congrArg (Y.fiber z).symm (DFunLike.congr_fun ((J z).isIntertwining' g) (X.fiber z f))

private theorem carry {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (e : U ≃ₗ[ℂ] W) {n : ℕ}
    {x : U} {d : ℂ} {a : Fin n → ℂ} {g : Fin n → U} {v : Fin n → W}
    (h : d • x = ∑ i, a i • g i) (hv : ∀ i, e (g i) = v i) :
    d • e x = ∑ i, a i • v i := by
  rw [← map_smul, h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hv]

/-- An expansion with a common scalar denominator becomes an expansion
in fixed vectors with meromorphic coefficients, even after scalar division. -/
theorem expansion (h : P.MeromorphicEntry Q K π J) {r : ℂ → ℂ} (hr : MeromorphicAt r 0)
    (f : P.toParabolic.sections (π 0)) :
    ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (v : Fin n → Q.toParabolic.sections (π 0)),
      (∀ i, MeromorphicAt (a i) 0) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        (r z)⁻¹ • X.operator Y J z f = ∑ i, a i z • v i := by
  obtain ⟨d, hd, ⟨t, ht⟩, hj⟩ := h
  obtain ⟨n, a, g, ha, hg, he⟩ := hj _ (X.flat f)
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0 := by
    by_contra hh
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), d z = 0 := hh
    exact ht (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) t)
  refine ⟨n, fun i z => (r z)⁻¹ * ((d z)⁻¹ * a i z), fun i => g i 0,
    fun i => hr.inv.mul ((hd 0 trivial).meromorphicAt.inv.mul (ha i 0 trivial).meromorphicAt), ?_⟩
  filter_upwards [hn] with z hz
  have hh : d z • X.operator Y J z f = ∑ i, a i z • g i 0 := by
    change d z • (Y.fiber z).symm (J z (X.fiber z f)) = _
    exact carry (Y.fiber z).symm (a := fun i => a i z) (g := fun i => g i z)
      (he z hz) (fun i => Y.symm_apply (hg i) z)
  rw [← inv_smul_smul₀ hz (X.operator Y J z f), hh, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]

end FlatPicture
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
