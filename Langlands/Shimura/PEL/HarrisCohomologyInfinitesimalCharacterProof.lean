import Langlands.Representation.Archimedean.CentralWignerLemma
import Langlands.Shimura.PEL.HarrisCoefficientCentralAction
import Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs

/-! # The full-centre Wigner lemma for Harris relative Lie algebra cohomology -/

noncomputable section

open Algebra NumberField Langlands.Archimedean
open ComplexLinkedLanglandsQuotientDuality (tr)
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "𝔤" => D.complexLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

attribute [local instance 100] LieRing.ofAssociativeRing

include C in
private theorem envelopingAdjoint_fixes_center (k : D.rationalInvolution.Points ℝ)
    {z : U} (hz : z ∈ Subalgebra.center ℂ U) :
    D.envelopingAdjoint k z = z := by
  let g := C.realSimilitudesEquiv D.totallyRealBasis k
  let u := harrisLieUnit n I C.distinguished g
  apply envMap_fixes_center_of_matrixChart (D.complexLieChartEquiv C) (D.complexAdjoint k) u _ hz
  intro x
  exact (D.complexLieChartEquiv_complexAdjoint C k x).trans
    (harrisAd_apply n I C.distinguished g (D.complexLieChartEquiv C x))

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Nonzero Harris relative cohomology forces equality of the infinitesimal characters
of the finite part and of the contragredient algebraic coefficients. -/
theorem harrisCohomologyInfinitesimalCharacter [FiniteDimensional L W] :
    HarrisCohomologyInfinitesimalCharacterStatement.{u,v,w,a,h} D C ρ := by
  intro hirr _χ _hξ P _hP hinf i hnonzero
  let φ := D.complexLieChartEquiv C
  let : FiniteDimensional ℂ (HarrisLieAlgebra n I) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ × (I → Matrix (Fin n) (Fin n) ℂ)))
  let : FiniteDimensional ℂ 𝔤 := FiniteDimensional.of_injective φ.toLinearMap φ.injective
  intro z
  obtain ⟨c, hc⟩ := hinf z.1 z.2
  rw [Algebra.algebraMap_eq_smul_one] at hc
  obtain ⟨b, hb⟩ := D.coefficientLie_central_scalar C ρ hirr (tr_mem_envelopingCenter z.2)
  have hdual := contragredient_scalar_of_tr_scalar (D.coefficientLie ρ) z.1 b hb
  have hEq : c = b := by
    by_contra hne
    have := hnonzero
    exact not_subsingleton (relativeCohomology D C ρ P i)
      (subsingleton_tensorCohomology_of_ne_centralScalars
        (D.archimedeanPair C) P.compactAction (D.coefficientKRepresentation C ρ)
        P.lie (D.coefficientLie ρ) P.isGKModule.2.2.2 (D.coefficientKRepresentation_coefficientLie C ρ)
        z.1 z.2 (fun k => D.envelopingAdjoint k.1) (fun k x => D.envelopingAdjoint_ι k.1 x)
        (fun k => envelopingAdjoint_fixes_center D C k.1 z.2) hc hdual hne i)
  exact ⟨b, hdual, hEq ▸ hc⟩

end Langlands.Shimura.KottwitzReal
