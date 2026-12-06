import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.PairingUnitHaar

/-! # Haar measure from the reduced-trace pairing -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace Langlands.CentralSimple

universe u v

variable {F A : Type u} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

/-- In a splitting chart the reduced-trace pairing is the trace of the matrix product. -/
theorem algebraMap_reducedTracePairing {L : Type v} [Field L] [Algebra F L]
    (e : L ⊗[F] A ≃ₐ[L] Matrix (Fin (reducedDegree F A)) (Fin (reducedDegree F A)) L)
    (x y : A) :
    algebraMap F L (reducedTracePairing F A x y) =
      (e (1 ⊗ₜ[F] x) * e (1 ⊗ₜ[F] y)).trace := by
  rw [reducedTracePairing_apply, algebraMap_reducedTraceLinear F A e, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The reduced-trace pairing is symmetric. -/
theorem reducedTracePairing_isSymm :
    LinearMap.BilinForm.IsSymm (reducedTracePairing F A) := by
  refine ⟨fun x y => ?_⟩
  let e := finiteGaloisSplittingChart F A
  apply (algebraMap F (finiteGaloisSplittingField F A)).injective
  change algebraMap F (finiteGaloisSplittingField F A) (reducedTracePairing F A x y) =
    algebraMap F (finiteGaloisSplittingField F A) (reducedTracePairing F A y x)
  rw [algebraMap_reducedTracePairing e, algebraMap_reducedTracePairing e, Matrix.trace_mul_comm]

/-- Splitting and testing against matrix units give nondegeneracy of the reduced-trace pairing. -/
theorem reducedTracePairing_nondegenerate : (reducedTracePairing F A).Nondegenerate := by
  let L := finiteGaloisSplittingField F A
  let e := finiteGaloisSplittingChart F A
  have hleft (x : A) (hx : ∀ y, reducedTracePairing F A x y = 0) : x = 0 := by
    let X := e (1 ⊗ₜ[F] x)
    have hX : X = 0 := Matrix.ext_iff_trace_mul_right.mpr fun Y => by
      obtain ⟨y, rfl⟩ := e.surjective Y
      simp only [Matrix.zero_mul, Matrix.trace_zero]
      induction y using TensorProduct.inductionOn with
      | tmul t y =>
        have h := algebraMap_reducedTracePairing e x y
        rw [hx y, map_zero] at h
        rw [show t ⊗ₜ[F] y = t • (1 ⊗ₜ[F] y) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, Matrix.mul_smul, Matrix.trace_smul, h.symm, smul_zero]
      | add y z hy hz => rw [map_add, mul_add, Matrix.trace_add, hy, hz, add_zero]
    apply (Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap F L).injective)
    apply e.injective
    change e (1 ⊗ₜ[F] x) = e (1 ⊗ₜ[F] (0 : A))
    rw [TensorProduct.tmul_zero, map_zero]
    exact hX
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  have he : reducedTracePairing F A y x = reducedTracePairing F A x y :=
    (reducedTracePairing_isSymm (F := F) (A := A)).eq y x
  exact he.trans (hy x)

/-- Conjugation by a unit preserves the reduced-trace pairing. -/
theorem reducedTracePairing_conj (g : Aˣ) (x y : A) :
    reducedTracePairing F A ((g : A) * x * ((g⁻¹ : Aˣ) : A))
      ((g : A) * y * ((g⁻¹ : Aˣ) : A)) = reducedTracePairing F A x y := by
  have h : ((g : A) * x * ((g⁻¹ : Aˣ) : A)) * ((g : A) * y * ((g⁻¹ : Aˣ) : A)) =
      ((g : A) * (x * y)) * ((g⁻¹ : Aˣ) : A) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  simp only [reducedTracePairing_apply, h]
  change reducedTracePairing F A ((g : A) * (x * y)) ((g⁻¹ : Aˣ) : A) =
    reducedTraceLinear F A (x * y)
  rw [(reducedTracePairing_isSymm (F := F) (A := A)).eq, reducedTracePairing_apply,
    ← mul_assoc, Units.inv_mul, one_mul]

end Langlands.CentralSimple

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Langlands.CentralSimple Langlands.BaseChange

variable (F A : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The self-dual additive measure on the algebra for the bicharacter
`(x, y) ↦ ψ (Trd (x y))` of the reduced-trace pairing, which is symmetric and nondegenerate.
Over a nonarchimedean local field, with the module topology on the algebra, this is an
additive Haar measure (`reducedTraceSelfDualMeasure_isAddHaarMeasure`), and applying the
Fourier transform twice for it sends a Schwartz–Bruhat function `φ` to `x ↦ φ (-x)`
(`bicharacterFourier_bicharacterFourier_selfDualMeasure`). -/
def reducedTraceSelfDualMeasure (ψ : UnitaryAdditiveCharacter F) : Measure A :=
  selfDualMeasure (pairingCharacter ψ (reducedTracePairing F A))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsModuleTopology F A] [BorelSpace Aˣ] in
/-- The unit normalization is the reduced-trace self-dual measure restricted to the units
with the inverse left-multiplication modulus as density. -/
theorem reducedTraceUnitHaar_eq (ψ : UnitaryAdditiveCharacter F) :
    reducedTraceUnitHaar F A ψ = ((reducedTraceSelfDualMeasure F A ψ).comap Units.val).withDensity
      (fun g => ((distribHaarChar A g : NNReal) : ENNReal)⁻¹) := rfl

omit [T2Space A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
/-- The reduced-trace self-dual measure is an additive Haar measure. -/
theorem reducedTraceSelfDualMeasure_isAddHaarMeasure (ψ : UnitaryAdditiveCharacter F) :
    (reducedTraceSelfDualMeasure F A ψ).IsAddHaarMeasure := by
  let : IsFiniteDimensionalOverLocalField F A := ⟨inferInstance, inferInstance⟩
  exact isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ
    (reducedTracePairing_isSymm (F := F) (A := A))
    (reducedTracePairing_nondegenerate (F := F) (A := A)))

/-- The reduced-trace normalization is a Haar measure on the actual unit group. -/
theorem reducedTraceUnitHaar_isHaarMeasure (ψ : UnitaryAdditiveCharacter F) :
    (reducedTraceUnitHaar F A ψ).IsHaarMeasure := by
  let : IsFiniteDimensionalOverLocalField F A := ⟨inferInstance, inferInstance⟩
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.symm.totallyDisconnectedSpace
  let hval := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : TotallyDisconnectedSpace Aˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let μ := selfDualMeasure (pairingCharacter ψ (reducedTracePairing F A))
  have hs : IsSelfDualBicharacter (pairingCharacter ψ (reducedTracePairing F A)) :=
    isSelfDualBicharacter_pairingCharacter ψ
      (reducedTracePairing_isSymm (F := F) (A := A))
      (reducedTracePairing_nondegenerate (F := F) (A := A))
  let : μ.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure hs
  obtain ⟨w, _, hw, hwHaar⟩ := unitHaarDensity hval μ
  unfold reducedTraceUnitHaar
  rw [show (fun g : Aˣ => (w g : ENNReal)) =
    (fun g : Aˣ => ((distribHaarChar A g : NNReal) : ENNReal)⁻¹) from funext hw] at hwHaar
  exact hwHaar

/-- The reduced-trace Haar measure is right invariant. -/
theorem reducedTraceUnitHaar_isMulRightInvariant (ψ : UnitaryAdditiveCharacter F) :
    (reducedTraceUnitHaar F A ψ).IsMulRightInvariant := by
  let μ := reducedTraceUnitHaar F A ψ
  let : μ.IsHaarMeasure := reducedTraceUnitHaar_isHaarMeasure F A ψ
  exact pairingUnitHaarUnimodularity F A (reducedTracePairing F A) μ
    ⟨reducedTracePairing_isSymm, reducedTracePairing_nondegenerate, reducedTracePairing_conj⟩

end Langlands.HarmonicAnalysis.UnitConjugation
