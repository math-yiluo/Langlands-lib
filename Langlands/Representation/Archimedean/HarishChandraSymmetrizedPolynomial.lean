import Langlands.Algebra.SymmetricAlgebraEnvelopingSymmetrization
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint
import Langlands.Representation.Archimedean.HarishChandraTransverseCovectorPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# The symmetrized Harish-Chandra conormal polynomial
-/

noncomputable section

open Langlands.Algebra Langlands.Geometry.Manifold Module
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

private theorem eval_symmetricCoordinates {L ι : Type*} [AddCommGroup L] [Module ℝ L]
    [Finite ι] [DecidableEq ι] (b : Basis ι ℝ L) (ξ : Module.Dual ℝ L) (s : SymmetricAlgebra ℝ L) :
    MvPolynomial.eval (b.dualBasis.repr ξ) (SymmetricAlgebra.equivMvPolynomial b s) =
      SymmetricAlgebra.lift ξ s := by
  have h : (MvPolynomial.aeval (b.dualBasis.repr ξ)).comp
      (SymmetricAlgebra.equivMvPolynomial b).toAlgHom = SymmetricAlgebra.lift ξ := by
    apply SymmetricAlgebra.algHom_ext
    apply b.ext
    intro i
    simp
  exact AlgHom.congr_fun h s

private theorem symmetricCoordinates_fixed_of_eval {L ι : Type*} [AddCommGroup L] [Module ℝ L]
    [Finite ι] [DecidableEq ι] (b : Basis ι ℝ L) (A : L →ₗ[ℝ] L) (p : MvPolynomial ι ℝ)
    (hp : ∀ ξ : Module.Dual ℝ L,
      MvPolynomial.eval (b.dualBasis.repr (ξ.comp A)) p = MvPolynomial.eval (b.dualBasis.repr ξ) p) :
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℝ L).comp A)
        ((SymmetricAlgebra.equivMvPolynomial b).symm p) =
      (SymmetricAlgebra.equivMvPolynomial b).symm p := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  apply e.injective
  apply MvPolynomial.funext
  intro v
  let ξ := b.dualBasis.repr.symm (Finsupp.equivFunOnFinite.symm v)
  have hv : (b.dualBasis.repr ξ : ι → ℝ) = v := by
    simp only [ξ, LinearEquiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]
  have hcomp : (SymmetricAlgebra.lift ξ).comp
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℝ L).comp A)) =
        SymmetricAlgebra.lift (ξ.comp A) := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    simp
  change MvPolynomial.eval v (e (SymmetricAlgebra.lift _ (e.symm p))) =
    MvPolynomial.eval v (e (e.symm p))
  rw [← hv, eval_symmetricCoordinates, eval_symmetricCoordinates]
  rw [← AlgHom.comp_apply, hcomp, ← eval_symmetricCoordinates b (ξ.comp A)]
  rw [← eval_symmetricCoordinates b ξ, AlgEquiv.apply_symm_apply]
  exact hp ξ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "Sℝ" => SymmetricAlgebra ℝ 𝔤
local notation "Sℂ" => SymmetricAlgebra ℂ 𝔤ℂ

private def realSymmetricToComplex : Sℝ →ₐ[ℝ] Sℂ :=
  SymmetricAlgebra.lift (((SymmetricAlgebra.ι ℂ 𝔤ℂ).restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ 𝔤 1))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
private theorem realSymmetricToComplex_ι (x : 𝔤) :
    realSymmetricToComplex I (SymmetricAlgebra.ι ℝ 𝔤 x) =
      SymmetricAlgebra.ι ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] x) :=
  SymmetricAlgebra.lift_ι_apply (((SymmetricAlgebra.ι ℂ 𝔤ℂ).restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ 𝔤 1)) x

/-- The conormal polynomial as a symmetric tensor over the complexified Lie algebra. -/
def harishChandraSymmetricSymbol (hG : IsHarishChandraClass (G := G) I) : Sℂ :=
  MvPolynomial.aeval (fun i ↦ SymmetricAlgebra.ι ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] (𝔟) i))
    (harishChandraTransverseCovectorPolynomial I hG)

/-- The normalized symmetrization of the conormal polynomial. -/
def harishChandraSymmetrizedPolynomial (hG : IsHarishChandraClass (G := G) I) : 𝔘 :=
  UniversalEnveloping.symmetricAlgebraSymmetrize ℂ 𝔤ℂ (harishChandraSymmetricSymbol I hG)

private theorem symmetricLift_fixes_harishChandraSymmetricSymbol
    (hG : IsHarishChandraClass (G := G) I) (g : G) :
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ 𝔤ℂ).comp (complexAdjointLieHom I g).toLinearMap)
        (harishChandraSymmetricSymbol I hG) = harishChandraSymmetricSymbol I hG := by
  let A := (groupTangentConjugation I g).toLinearMap
  let r := realSymmetricToComplex (G := G) I
  let s := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℝ 𝔤).comp A)
  let t := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ 𝔤ℂ).comp (complexAdjointLieHom I g).toLinearMap)
  let q := (SymmetricAlgebra.equivMvPolynomial (𝔟)).symm
    (harishChandraTransverseCovectorPolynomial I hG)
  have hr : harishChandraSymmetricSymbol I hG = r q := by
    have h : MvPolynomial.aeval (fun i ↦ SymmetricAlgebra.ι ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] (𝔟) i)) =
        r.comp (SymmetricAlgebra.equivMvPolynomial (𝔟)).symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
      change _ = realSymmetricToComplex I ((SymmetricAlgebra.equivMvPolynomial (𝔟)).symm
        (MvPolynomial.X i))
      rw [SymmetricAlgebra.equivMvPolynomial_symm_X, realSymmetricToComplex_ι]
    exact AlgHom.congr_fun h _
  have hcomm : (t.restrictScalars ℝ).comp r = r.comp s := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change t (r (SymmetricAlgebra.ι ℝ 𝔤 x)) = r (s (SymmetricAlgebra.ι ℝ 𝔤 x))
    simp only [t, r, s, realSymmetricToComplex_ι, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply]
    change (SymmetricAlgebra.ι ℂ 𝔤ℂ) (complexGroupAdjoint I g ((1 : ℂ) ⊗ₜ[ℝ] x)) =
      (SymmetricAlgebra.ι ℂ 𝔤ℂ) ((1 : ℂ) ⊗ₜ[ℝ] A x)
    rw [complexGroupAdjoint, LinearMap.baseChange_tmul]
  have hfix : s q = q :=
    symmetricCoordinates_fixed_of_eval (𝔟) A _
      (eval_harishChandraTransverseCovectorPolynomial_comp_adjoint I hG g)
  change t (harishChandraSymmetricSymbol I hG) = harishChandraSymmetricSymbol I hG
  rw [hr]
  calc
    t (r q) = r (s q) := AlgHom.congr_fun hcomm q
    _ = r q := congrArg r hfix

/-- The symmetrized polynomial is fixed by the adjoint action of the whole group. -/
theorem adjointEnveloping_harishChandraSymmetrizedPolynomial
    (hG : IsHarishChandraClass (G := G) I) (g : G) :
    adjointEnveloping I g (harishChandraSymmetrizedPolynomial I hG) =
      harishChandraSymmetrizedPolynomial I hG := by
  unfold harishChandraSymmetrizedPolynomial
  rw [UniversalEnveloping.map_symmetricAlgebraSymmetrize ℂ 𝔤ℂ
    (adjointEnveloping I g) (complexAdjointLieHom I g).toLinearMap
    (fun x ↦ UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x)]
  rw [symmetricLift_fixes_harishChandraSymmetricSymbol I hG g]

end Langlands.Archimedean
