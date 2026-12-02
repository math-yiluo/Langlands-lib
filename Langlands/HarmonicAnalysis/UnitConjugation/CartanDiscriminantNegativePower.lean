import Langlands.Analysis.Local.HomogeneousPolynomialNegativePower
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Small negative powers of the distinguished adjoint coefficient on Cartan slices -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Set

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
  (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]

/-- The adjoint coefficient has a locally integrable small negative power on
any linear slice that contains an ambient-regular point. -/
def CartanDiscriminantNegativePowerStatement
    (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F] (A : Type v)
    [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] : Prop :=
  ∀ (C : Submodule F A) (x : C), (x : A) ∈ regularSet F A →
    ∃ δ : ℝ, 0 < δ ∧ ∀ [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [μ.IsAddHaarMeasure],
      LocallyIntegrable (fun y : C => ‖adjointEta F (y : A)‖ ^ (-δ)) μ

theorem cartanDiscriminantNegativePower : CartanDiscriminantNegativePowerStatement F A := by
  classical
  intro C x hx
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : ProperSpace C := FiniteDimensional.proper F C
  let b := Module.finBasis F C
  let e := b.equivFun.toContinuousLinearEquiv
  let L := (LieAlgebra.ad F A).toLinearMap.comp C.subtype
  let r := lieAlgebraRank F A
  let d := Module.finrank F A - r
  let P := (LinearMap.polyCharpoly L b).coeff r
  have hEta (y : C) : adjointEta F (y : A) = MvPolynomial.eval (e y) P := by
    change adjointEta F (y : A) = MvPolynomial.eval (b.repr y) P
    have h := LinearMap.polyCharpoly_coeff_eval L b y r
    simpa only [P, r, adjointEta, L, LinearMap.comp_apply, Submodule.subtype_apply,
      LieHom.coe_toLinearMap, adjointEndomorphism_eq_ad] using h.symm
  have hp : P ≠ 0 := fun h => hx (by rw [hEta, h, map_zero])
  have hr : r ≤ Module.finrank F A := by
    have h := (lieAlgebraRank_le F (x : A)).trans
      (Polynomial.natTrailingDegree_le_natDegree _)
    rwa [LinearMap.charpoly_natDegree] at h
  have hhom : P.IsHomogeneous d :=
    LinearMap.polyCharpoly_coeff_isHomogeneous L b r d (Nat.add_sub_of_le hr)
  obtain ⟨δ, hδ, hi⟩ := Langlands.Analysis.homogeneousPolynomialNegativePower P d hhom hp
  refine ⟨δ, hδ, ?_⟩
  intro _ _ μ _
  let ν := μ.map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hpres : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  apply locallyIntegrable_iff.mpr
  intro K hK
  have h := (hi ν).integrableOn_isCompact (hK.image e.continuous)
  have h' := (hpres.integrableOn_image e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).1 h
  change IntegrableOn (fun y : C => ‖MvPolynomial.eval (e y) P‖ ^ (-δ)) K μ at h'
  simpa only [← hEta] using h'

end Langlands.HarmonicAnalysis.UnitConjugation
