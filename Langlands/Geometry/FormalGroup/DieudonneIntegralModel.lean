import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # Integral models in one rational Dieudonné module -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct nonZeroDivisors
noncomputable section
universe u
namespace Langlands.DieudonneModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "σ" => WittVector.frobeniusEquiv p k

/-- An integral Dieudonné module embedded as a full lattice, with the two
operators induced by a fixed isocrystal. -/
structure IntegralModel (M N : DieudonneModule p k) where
  embed : N.X →ₗ[W] M.RationalSpace
  inj : Function.Injective embed
  span : Submodule.span L (Set.range embed) = ⊤
  frob : ∀ x, embed (N.F x) = M.rationalFrobenius (embed x)
  versch : ∀ x, embed (N.V x) = M.rationalVerschiebung (embed x)

variable {M N P : DieudonneModule p k}
namespace IntegralModel

/-- The original integral structure. -/
def standard (M : DieudonneModule p k) : IntegralModel M M where
  embed := TensorProduct.mk W L M.X 1
  inj := by
    let j := TensorProduct.mk W L M.X 1
    let : IsLocalizedModule W⁰ j := IsLocalization.tensorProduct_isLocalizedModule W⁰ L
    intro x y h
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_iff_exists W⁰ j).mp h
    exact smul_right_injective M.X (nonZeroDivisors.ne_zero a.property) ha
  span := by
    apply top_unique
    intro z hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul a x =>
      have h : (1 : L) ⊗ₜ[W] x ∈ Submodule.span L (Set.range (TensorProduct.mk W L M.X 1)) :=
        Submodule.subset_span ⟨x, rfl⟩
      have ha := Submodule.smul_mem _ a h
      change (a * 1) ⊗ₜ[W] x ∈ _ at ha
      rw [mul_one] at ha
      exact ha
  frob := by
    intro x
    change (1 : L) ⊗ₜ[W] M.F x = M.rationalFrobenius (1 ⊗ₜ[W] x)
    rw [rationalFrobenius_tmul, map_one]
  versch := by
    intro x
    change (1 : L) ⊗ₜ[W] M.V x = M.rationalVerschiebung (1 ⊗ₜ[W] x)
    rw [rationalVerschiebung_tmul, map_one]

/-- Restrict both semilinear operators to a stable lattice. -/
def ofLattice (M : DieudonneModule p k) (Λ : Submodule W M.RationalSpace)
    [Submodule.IsLattice L Λ] (hF : ∀ x ∈ Λ, M.rationalFrobenius x ∈ Λ)
    (hV : ∀ x ∈ Λ, M.rationalVerschiebung x ∈ Λ) : DieudonneModule p k where
  X := Λ
  F :=
    { toFun := fun x => ⟨M.rationalFrobenius x, hF x x.property⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := by
        intro a x
        apply Subtype.ext
        change M.rationalFrobenius (a • x.val) = (σ) a • M.rationalFrobenius x.val
        rw [← IsScalarTower.algebraMap_smul L, map_smulₛₗ,
          ← IsScalarTower.algebraMap_smul L ((σ) a)]
        exact congrArg (fun b : L => b • M.rationalFrobenius x.val)
          (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) («L» := L) (σ) a) }
  V :=
    { toFun := fun x => ⟨M.rationalVerschiebung x, hV x x.property⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := by
        intro a x
        apply Subtype.ext
        change M.rationalVerschiebung (a • x.val) = (σ).symm a • M.rationalVerschiebung x.val
        rw [← IsScalarTower.algebraMap_smul L, map_smulₛₗ,
          ← IsScalarTower.algebraMap_smul L ((σ).symm a)]
        exact congrArg (fun b : L => b • M.rationalVerschiebung x.val)
          (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) («L» := L) (σ).symm a) }
  FV := by
    intro x
    apply Subtype.ext
    change M.rationalFrobenius (M.rationalVerschiebung x.val) = (p : W) • x.val
    rw [rationalFV, ← IsScalarTower.algebraMap_smul L (p : W), map_natCast]
  VF := by
    intro x
    apply Subtype.ext
    change M.rationalVerschiebung (M.rationalFrobenius x.val) = (p : W) • x.val
    rw [rationalVF, ← IsScalarTower.algebraMap_smul L (p : W), map_natCast]

/-- Transport an integral model along a Dieudonné isomorphism. -/
def reindex (a : IntegralModel M N) (e : P.X ≃ₗ[W] N.X)
    (he : P.Intertwines N e.toLinearMap) : IntegralModel M P where
  embed := a.embed.comp e.toLinearMap
  inj := a.inj.comp e.injective
  span := by
    change Submodule.span L (Set.range (a.embed ∘ e)) = ⊤
    rw [Function.Surjective.range_comp e.surjective, a.span]
  frob x := by
    change a.embed (e.toLinearMap (P.F x)) = _
    rw [he.1, a.frob]; rfl
  versch x := by
    change a.embed (e.toLinearMap (P.V x)) = _
    rw [he.2, a.versch]; rfl

/-- The integral model given by the specified lattice itself. -/
def lattice (M : DieudonneModule p k) (Λ : Submodule W M.RationalSpace)
    [Submodule.IsLattice L Λ] (hF : ∀ x ∈ Λ, M.rationalFrobenius x ∈ Λ)
    (hV : ∀ x ∈ Λ, M.rationalVerschiebung x ∈ Λ) : IntegralModel M (ofLattice M Λ hF hV) where
  embed := Λ.subtype
  inj := Λ.subtype_injective
  span := by
    change Submodule.span L (LinearMap.range Λ.subtype : Set M.RationalSpace) = ⊤
    rw [Submodule.range_subtype]
    exact Submodule.IsLattice.span_eq_top (A := L)
  frob _ := rfl
  versch _ := rfl

private theorem clearOne (j : IntegralModel M P) (x : M.RationalSpace) :
    ∃ d : W, d ≠ 0 ∧ d • x ∈ LinearMap.range j.embed := by
  have hx : x ∈ Submodule.span L (Set.range j.embed) := by
    rw [j.span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y h => exact ⟨1, one_ne_zero, by rw [one_smul]; exact h⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact Submodule.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, hb, hzb⟩ := hz
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ b hya
    · rw [mul_smul]
      exact Submodule.smul_mem _ a hzb
  | smul q y _ hy =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, c, hc⟩ := IsLocalization.exists_integer_multiple W⁰ q
    refine ⟨b.val * a, mul_ne_zero (nonZeroDivisors.ne_zero b.property) ha, ?_⟩
    change algebraMap W L c = b.val • q at hc
    rw [mul_smul, smul_comm a q, ← smul_assoc, ← hc, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ c hya

private theorem clearRange (j : IntegralModel M P) {S : Submodule W M.RationalSpace}
    (hS : S.FG) : ∃ d : W, d ≠ 0 ∧ ∀ x ∈ S, d • x ∈ LinearMap.range j.embed := by
  classical
  obtain ⟨s, rfl⟩ := hS
  choose d hd hdx using j.clearOne
  refine ⟨∏ x ∈ s, d x, Finset.prod_ne_zero_iff.mpr (fun x _ => hd x), fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rw [← Finset.mul_prod_erase s d hx, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (hdx x)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ r hy

/-- After multiplying by a power of `p`, the identity of the rational space
restricts to a morphism between any two integral models. -/
theorem compare (i : IntegralModel M N) (j : IntegralModel M P) :
    ∃ (a : ℕ) (u : N.Hom P), ∀ x, j.embed (u.val x) = (p ^ a : ℕ) • i.embed x := by
  obtain ⟨d, hd, h⟩ := j.clearRange (Submodule.fg_range i.embed)
  obtain ⟨a, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' d hd
  have hmem : ∀ x, (p ^ a : ℕ) • i.embed x ∈ LinearMap.range j.embed := by
    intro x
    have hx := (LinearMap.range j.embed).smul_mem (↑b⁻¹ : W)
      (h (i.embed x) (LinearMap.mem_range_self i.embed x))
    rw [← mul_smul, mul_comm, mul_assoc, Units.mul_inv, mul_one,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hx
    exact hx
  let w := LinearMap.codRestrict (LinearMap.range j.embed) ((p ^ a : ℕ) • i.embed) hmem
  let u := (LinearEquiv.ofInjective j.embed j.inj).symm.toLinearMap.comp w
  have hu : ∀ x, j.embed (u x) = (p ^ a : ℕ) • i.embed x :=
    fun x => LinearEquiv.ofInjective_symm_apply j.embed (h := j.inj) (w x)
  refine ⟨a, ⟨u, ?_⟩, hu⟩
  change N.Intertwines P u
  constructor <;> intro x <;> apply j.inj
  · rw [hu, j.frob, hu, i.frob, map_nsmul]
  · rw [hu, j.versch, hu, i.versch, map_nsmul]

end IntegralModel
end Langlands.DieudonneModule
