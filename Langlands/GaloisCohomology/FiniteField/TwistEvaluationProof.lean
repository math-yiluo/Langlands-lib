import Langlands.GaloisCohomology.FiniteField.TwistEvaluation
import Langlands.GaloisCohomology.FiniteField.GeometricEvaluationProof
import Langlands.GroupTheory.CoinvariantExtension

/-! # Geometric evaluation and extension on twisted classes -/

namespace Langlands.ProfiniteCohomology

open Langlands.GroupTheory

universe u v w

/-- The two coboundary maps have the same image after changing notation. -/
private theorem twistRange (k : Type u) [Field k] (P : Type u) [CommGroup P]
    [MulDistribMulAction (Gal(AlgebraicClosure k/k)) P] (γ : Gal(AlgebraicClosure k/k)) :
    (LinearMap.range ((twistModule k P).ρ γ - 1)).toAddSubgroup =
      (twistChange (MulDistribMulAction.toMulEquiv P γ)).range.toAddSubgroup := by
  let σ := MulDistribMulAction.toMulEquiv P γ
  ext x
  change (∃ h : P, σ h / h = x.toMul) ↔
    ∃ h : P, h * (σ h)⁻¹ = x.toMul
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h⁻¹, by rw [map_inv, inv_inv, mul_comm, ← div_eq_mul_inv, hh]⟩
  · rintro ⟨h, hh⟩
    exact ⟨h⁻¹, by rw [map_inv, div_eq_mul_inv, inv_inv, mul_comm, hh]⟩

/-- Evaluation on twisted classes and finite-order extension of characters. -/
theorem twistEvaluation : TwistEvaluationStatement.{u,v,w} := by
  intro k _ _ P _ _ _
  let γ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  let σ := MulDistribMulAction.toMulEquiv P γ
  let A := twistModule k P
  obtain ⟨f, hf⟩ := (geometricEvaluation k).2 (ULift.{u} ℤ) A
  let q : (A ⧸ LinearMap.range (A.ρ γ - 1)) ≃+ Additive (TwistCoinvariants σ) :=
    QuotientAddGroup.quotientAddEquivOfEq (twistRange k P γ)
  let t := (q.addSubgroupMap (AddCommGroup.torsion _)).trans
    (AddEquiv.addSubgroupCongr q.map_torsion)
  let e : Multiplicative (cohomology A 1) ≃* CommGroup.torsion (TwistCoinvariants σ) :=
    AddEquiv.toMultiplicativeLeft (f.trans t)
  refine ⟨e, ?_, ?_⟩
  · intro z
    exact congrArg (fun a => (q a).toMul) (hf z)
  · intro B _ _ σB c hc hσ hLang D _ κ
    obtain ⟨χ, horder, hfinite, hχ⟩ :=
      (coinvariantExtension P B σ σB c hc hσ hLang).2.2.2 D (κ.comp e.symm.toMonoidHom)
    refine ⟨χ, horder, hfinite, fun x => ?_⟩
    exact (hχ (e x)).trans (congrArg κ (e.symm_apply_apply x))

end Langlands.ProfiniteCohomology
