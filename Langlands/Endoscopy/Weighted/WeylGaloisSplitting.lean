import Langlands.Endoscopy.Weighted.WeylCup
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Group.Basic

/-! # Locally constant cochains for a change of Weyl action -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open groupCohomology

variable {Γ W M N : Type*} [TopologicalSpace Γ]

/-- A cochain on the dense subgroup obtained by restriction of a locally
constant map on the larger group. The domain may also be a product. -/
def ExtendsLocally (π : W → Γ) (f : W → M) : Prop :=
  ∃ u : Γ → M, IsLocallyConstant u ∧ ∀ w, u (π w) = f w

namespace ExtendsLocally
variable {π : W → Γ} {f : W → M} (h : ExtendsLocally π f)

def lift : Γ → M := h.choose

theorem lc : IsLocallyConstant h.lift := h.choose_spec.1

theorem restrict (w : W) : h.lift (π w) = f w := h.choose_spec.2 w

include h

theorem comp (u : M → N) : ExtendsLocally π (fun w => u (f w)) :=
  ⟨u ∘ h.lift,h.lc.comp u,fun w => congrArg u (h.restrict w)⟩

theorem comp₂ {A : Type*} {g : W → A} (k : ExtendsLocally π g) (u : M → A → N) :
    ExtendsLocally π (fun w => u (f w) (g w)) :=
  ⟨_, h.lc.comp₂ k.lc u,fun w => congrArg₂ u (h.restrict w) (k.restrict w)⟩

/-- Specialize a family of cochains along a varying locally constant index. -/
theorem diagonal {g : M → W → N} (k : ∀ m, ExtendsLocally π (g m)) :
    ExtendsLocally π (fun w => g (f w) w) := by
  refine ⟨fun x => (k (h.lift x)).lift x, ?_, fun w => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [h.lc.eventually_eq x,(k (h.lift x)).lc.eventually_eq x] with y he hy
    rw [he,hy]
  · dsimp only
    rw [h.restrict,(k _).restrict]

end ExtendsLocally

section Differential
variable [Group Γ] [IsTopologicalGroup Γ] [Group W] [CommGroup M]
  [MulDistribMulAction Γ M] [MulDistribMulAction W M] {π : W →* Γ}

/-- A coboundary with locally constant primitive. -/
def LocallySplit (a : Γ × Γ → M) : Prop :=
  ∃ u : Γ → M, IsLocallyConstant u ∧ ∀ g h, g • u h / u (g * h) * u g = a (g,h)

theorem locallySplit_of_dense (hd : DenseRange π) (ha : ∀ w (m : M), π w • m = w • m)
    (hm : ∀ m : M, IsLocallyConstant (fun g : Γ => g • m))
    {a : Γ × Γ → M} (hc : IsLocallyConstant a) {f : W → M} (hf : ExtendsLocally π f)
    (he : ∀ g h, g • f h / f (g * h) * f g = a (π g,π h)) : LocallySplit a := by
  let b : Γ × Γ → M := fun x => x.1 • hf.lift x.2 / hf.lift (x.1 * x.2) * hf.lift x.1
  have hb : IsLocallyConstant b := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [(hf.lc.comp_continuous continuous_fst).eventually_eq x,
      (hf.lc.comp_continuous continuous_snd).eventually_eq x,
      (hf.lc.comp_continuous continuous_mul).eventually_eq x,
      ((hm (hf.lift x.2)).comp_continuous continuous_fst).eventually_eq x] with y h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
    unfold b
    rw [h₁,h₂,h₃,h₄]
  have hba : b = a := by
    let : TopologicalSpace M := ⊥
    let : DiscreteTopology M := ⟨rfl⟩
    apply (hd.prodMap hd).equalizer hb.continuous hc.continuous
    funext ⟨g,h⟩
    change π g • hf.lift (π h) / hf.lift (π g * π h) * hf.lift (π g) = a (π g,π h)
    rw [← map_mul,hf.restrict,hf.restrict,hf.restrict,ha,he]
  exact ⟨_,hf.lc,fun g h => congrFun hba (g,h)⟩

end Differential

namespace Splitting
open Extension
variable {H G K M : Type*} [Group H] [Group G] [Group K] [CommGroup M]
  [MulDistribMulAction H M] {f : H × H → M}
  {ρ : K →* H} {j i : G →* H} {α : G →* MulAut K}
  {hf : IsMulCocycle₂ f} (S : Splitting hf ρ j α) (T : Twist ρ j i α)

/-- Only the mixed values at a Weyl element and a reference element
are needed in addition to the twisting cocycle. -/
theorem extends_twisted {π : G → Γ} (hw : ExtendsLocally π T.w)
    (hm : ∀ k, ExtendsLocally π (fun g => f (ρ k,j g))) :
    ExtendsLocally π (fun g => (S.twisted T g).scalar) := by
  have hu := hw.comp₂ (hw.diagonal (g := fun k g => f (ρ k,j g)) hm)
    (fun k z => (S.lift k).scalar * z)
  simpa only [twisted,scalar_mul,S.over,sectionOf,smul_one,mul_one] using hu

variable [MulDistribMulAction G M]

theorem differential (hρ : ∀ k (a : M), ρ k • a = a) (hj : ∀ g (a : M), j g • a = g • a)
    (g h : G) : g • (S.twisted T h).scalar / (S.twisted T (g * h)).scalar *
      (S.twisted T g).scalar = f (j g,j h) / f (i g,i h) := by
  have he := congrArg Extension.scalar (S.twisted_mul T g h)
  rw [scalar_mul, S.base_twisted, S.base_twisted, scalar_mul, S.over, hρ, scalar_mul] at he
  have ha (a : M) : i g • a = g • a := by rw [T.eq, mul_smul, hρ, hj]
  have hb : (S.twisted T (g * h)).scalar =
      (S.lift (T.w (g * h))).scalar * f (ρ (T.w (g * h)), j g * j h) := by
    rw [twisted, scalar_mul, S.over, hρ, sectionOf, map_mul, mul_one]
  simp only [sectionOf, base_mul, ha, smul_one, one_mul] at he
  rw [mul_right_comm (S.lift (T.w (g * h))).scalar, ← hb] at he
  change g • (S.twisted T h).scalar / (S.twisted T (g * h)).scalar * (S.twisted T g).scalar =
    f (j g, j h) / f (i g, i h)
  rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_comm (g • _), he, mul_comm]


variable [Group Γ] [IsTopologicalGroup Γ] [MulDistribMulAction Γ M]

include S T in
theorem galois {π : G →* Γ} (hd : DenseRange π)
    (ha : ∀ w (m : M), π w • m = w • m)
    (hl : ∀ m : M, IsLocallyConstant (fun g : Γ => g • m))
    (hρ : ∀ k (m : M), ρ k • m = m) (hj : ∀ g (m : M), j g • m = g • m)
    (hw : ExtendsLocally π T.w) (hm : ∀ k, ExtendsLocally π (fun g => f (ρ k,j g)))
    {a b : Γ × Γ → M} (hc : IsLocallyConstant a) (hc' : IsLocallyConstant b)
    (ha₀ : ∀ g h, a (π g,π h) = f (j g,j h)) (hb₀ : ∀ g h, b (π g,π h) = f (i g,i h)) :
    LocallySplit (a / b) := by
  apply locallySplit_of_dense hd ha hl (hc.comp₂ hc' (· / ·)) (S.extends_twisted T hw hm)
  intro g h
  exact (S.differential T hρ hj g h).trans (congrArg₂ (· / ·) (ha₀ g h).symm (hb₀ g h).symm)

end Splitting
end Langlands.Endoscopy.Weighted.WeylCup
