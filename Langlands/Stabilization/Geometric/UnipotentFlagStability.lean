import Langlands.Stabilization.Geometric.UnipotentFlags

/-! # Stability of the distinguished part of the flag sum -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}

namespace LeviInduction

variable (I : LeviInduction A)

/-- Stably null tests admit stably null constant terms, and unipotent induction
is concentrated on the original identity part. -/
def StableRestriction (p : A.ζ.Part A.V) : Prop :=
  (∀ f ∈ A.D.stablyNull, ∃ g ∈ I.M.D.stablyNull, I.constantTerm f g) ∧
  ∀ μ ∈ I.M.D.Γunip, ∀ q, q ≠ p → I.indΓ μ q = 0

private theorem evaluate_indΓ (hs : I.StableRestriction p)
    {f : A.T.space} {g : I.M.T.space} (hg : I.constantTerm f g)
    (μ : I.M.D.Γ) (hμ : μ ∈ I.M.D.Γunip) :
    (I.indΓ μ p).val f = I.M.D.invariant μ g := by
  rw [← I.evaluates f g hg μ, finsum_eq_single _ p]
  intro q hq
  rw [hs.2 μ hμ q hq]
  rfl

theorem indΔ_stable (hs : I.StableRestriction p)
    (hp : ∀ μ, I.indΓ μ p ≠ 0 → μ ∈ I.M.D.Γunip)
    (δ : I.M.D.ΔE) (hd : δ ∈ I.M.D.Δ) :
    A.D.stablyNull ≤ LinearMap.ker (I.indΔ δ p).val := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := hs.1 f hf
  let ev : A.D.U p →ₗ[ℂ] ℂ := (LinearMap.applyₗ f).comp (A.D.U p).subtype
  let ev' : I.M.D.U δ.1 →ₗ[ℂ] ℂ := (LinearMap.applyₗ g).comp (I.M.D.U δ.1).subtype
  change ev ((I.M.D.transfer δ).sum fun μ a => a • I.indΓ μ p) = 0
  rw [DistributionBasis.transfer, Finsupp.sum_embDomain, Finsupp.sum, map_sum]
  by_cases h : I.M.ζ.IsUnipotentPart I.M.V δ.1
  · have hzero : ev' (I.M.D.B δ.1 δ.2) = 0 := hd hg
    rw [← (I.M.D.A δ.1).linearCombination_repr (I.M.D.B δ.1 δ.2),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hzero
    refine Eq.trans ?_ hzero
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul]
    exact congrArg (_ • ·) (I.evaluate_indΓ hs hfg ⟨δ.1, j⟩
      ((I.M.D.mem_Γunip_iff_part _).mpr h))
  · apply Finset.sum_eq_zero
    intro j _
    have hz : I.indΓ ⟨δ.1, j⟩ p = 0 := by
      by_contra hn
      exact h ((I.M.D.mem_Γunip_iff_part _).mp (hp _ hn))
    simp only [Function.Embedding.sigmaMk_apply, hz, smul_zero, map_zero]

end LeviInduction

variable [DecidableEq (Place F)] {S : Finset (Place F)}

namespace CoefficientCase

namespace Enlargement

variable (Y : A.Enlargement S) {q : A.ζ.Part S}

/-- Tensoring a stably null test with an extra-place test preserves stable
nullity. Each extra-place basis distribution is detected by some test. -/
def StableTensor : Prop :=
  (∀ f ∈ A.D.stablyNull, ∀ g, Y.P.tensor f g ∈ Y.D.stablyNull) ∧
  ∀ l, ∃ g, Y.I.stableOrbital l g ≠ 0

theorem stable_factor (ht : Y.StableTensor) (x : Y.ProductSummand q)
    (hx : Y.StableSource x) (hr : x.val.isRight) : (Y.factors x).1 ∈ A.D.Δ := by
  have h : Y.I.productE (Y.factors x).1 (Y.factors x).2 ∈ Y.D.Δ := by
    rw [show Y.I.productE (Y.factors x).1 (Y.factors x).2 =
        ⟨q, Y.C.summandIndex x.val⟩ from x.property.choose_spec]
    rcases x with ⟨a | j, _⟩
    · cases hr
    · exact hx.2.1.2
  intro f hf
  obtain ⟨g, hg⟩ := ht.2 (Y.factors x).2
  have hz : Y.D.endoscopic (Y.I.productE (Y.factors x).1 (Y.factors x).2) (Y.P.tensor f g) = 0 :=
    h (ht.1 f hf g)
  rw [Y.I.productE_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_right hg

end Enlargement

omit [DecidableEq (Place F)] in
theorem project_stable (δ : A.D.ΔE) (hd : δ ∈ A.D.Δ) :
    A.D.stablyNull ≤ LinearMap.ker (A.transferImage (A.projectΓ p) δ).val := by
  rcases δ with ⟨q, j⟩
  by_cases h : q = p
  · subst q
    rw [A.transferImage_projectΓ]
    exact hd
  · rw [A.transferImage_projectΓ_of_ne p q h]
    exact fun _ _ => rfl

namespace StableLevel

variable (R : StableLevel A p S)

/-- Local conditions on test functions and support for the distinguished terms. -/
def StabilityInputs : Prop :=
  R.X.full.StableTensor ∧
  ∀ i, (R.X.sub i).StableTensor ∧ (R.L.levi i).StableRestriction p

theorem image_stable (ht : R.StabilityInputs) (hst : ∀ x, R.Q.StableSource x) (x : R.Dist) :
    A.D.stablyNull ≤ LinearMap.ker (R.Q.image x.val).val := by
  rcases x with ⟨x | ⟨i, x⟩, hx⟩
  · exact project_stable _ (R.X.full.stable_factor ht.1 x (hst (.inl x)) hx)
  · exact (R.L.levi i).indΔ_stable (ht.2 i).2 (R.Q.induction i) _
      ((R.X.sub i).stable_factor (ht.2 i).1 x (hst (.inr ⟨i, x⟩)) hx)

theorem stableVector_stable (ht : R.StabilityInputs) (hst : ∀ x, R.Q.StableSource x) :
    A.D.stablyNull ≤ LinearMap.ker R.stableVector.val := by
  intro f hf
  let ev : A.D.U p →ₗ[ℂ] ℂ := (LinearMap.applyₗ f).comp (A.D.U p).subtype
  change ev R.stableVector = 0
  rw [stableVector, map_sum]
  apply Finset.sum_eq_zero
  intro x _
  have hx : ev (R.Q.image x.val) = 0 := R.image_stable ht hst x hf
  rw [stableTerm, map_smul, hx, smul_zero]

theorem contribution_apply (ht : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    (hst : ∀ x, R.Q.StableSource x) (f : A.T.space)
    (hf : A.G.toMultipleGroup.IsQuasiSplit → f ∈ A.D.stablyNull) : R.contribution.val f = 0 := by
  by_cases h : A.G.toMultipleGroup.IsQuasiSplit
  · rw [R.contribution_eq h]
    exact R.stableVector_stable (ht h) hst (hf h)
  · rw [R.contribution_eq_zero h]
    rfl

end StableLevel
end CoefficientCase
end Langlands.Stabilization.Geometric
