import Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement
import Langlands.BaseChange.CuspidalSigmaLiftConductor
import Langlands.BaseChange.CuspidalSigmaLiftExistenceProof
import Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair
import Langlands.BaseChange.DiscreteSeriesSigmaLiftReduction
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.GenericSigmaEllipticDiscreteProof
import Langlands.BaseChange.LocalCyclicBaseChangeReductionProof
import Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof
import Langlands.BaseChange.SigmaLiftFibreReduction
import Langlands.BaseChange.SigmaLiftGeneratorIndependenceProof
import Langlands.BaseChange.SigmaLiftSelfPairLFactor
import Langlands.BaseChange.SigmaLiftTwistProof
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationOfTwisted

/-!
# Certified local cyclic base change of prime degree

Finite elliptic trace separation gives the discrete-series lift existence and
fibre results used to construct the weak map. Generator independence gives
σ-lift certification of the same map for every nonidentity σ.
-/

noncomputable section

namespace Langlands.BaseChange

open Correspondence GeneralLinear Henniart.Numerical

universe uK uV

variable {p : ℕ} [Fact p.Prime]

private local instance (K : PadicField.{uK} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology

private local instance (K : PadicField.{uK} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel

private local instance (K : PadicField.{uK} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField

private local instance (K : PadicField.{uK} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

variable (S : CyclicPrimeStep.{uK} p)

local notation "Fₛ" => S.base.Carrier
local notation "Eₛ" => S.top.Carrier

private local instance : Algebra Fₛ Eₛ := S.algebra

private local instance : FiniteDimensional Fₛ Eₛ := S.finiteDimensional

private local instance : IsModuleTopology Fₛ Eₛ := by
  let := Weil.Local.extensionAlgebra_isScalarTower S.base S.top S.embedding
  exact PadicField.padicTowerModuleTopology p S.base S.top

/-- Every nonidentity element of the Galois group of a cyclic step of prime degree generates
the group, so it makes the top field a cyclic algebra of the step's degree over the base. -/
private theorem isCyclicAlgebra_of_ne_one {σ : S.Gal} (hσ : σ ≠ 1) :
    IsCyclicAlgebra σ S.degree := by
  let : IsGalois Fₛ Eₛ := S.isGalois
  let : Fact (Nat.card S.Gal).Prime := ⟨S.card_prime⟩
  have hgen (g : S.Gal) : g ∈ Subgroup.zpowers σ := mem_zpowers_of_prime_card rfl hσ
  refine ⟨inferInstance, rfl, inferInstance, ?_, ?_⟩
  · rw [S.degree_eq_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hgen
  · intro x hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := Fₛ) (E := Eₛ) x).mpr
    intro g
    have hσx : σ ∈ MulAction.stabilizer S.Gal x := hx
    exact (Subgroup.zpowers_le.mpr hσx) (hgen g)

/-- A cyclic prime-degree step of p-adic fields has a weak base-change map on
supercuspidal classes certified by σ-lifts for every nonidentity `σ`. -/
theorem certifiedLocalCyclicBaseChange :
    CertifiedLocalCyclicBaseChangeStatement.{uK,uV} := by
  have hSeparation := ellipticDiscreteTraceSeparation.{uK,uK,uV,uV}
  have hDiscrete := discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion.{uK,uK,uV,uV}
    TraceFormula.generalLinearDiscreteSeriesGlobalizationOfTwisted
    TraceFormula.cuspidalCyclicBaseChangeLiftAnyDegree hSeparation genericSigmaEllipticDiscrete
  have hFibre := sigmaLiftFibre_of_ellipticTraceSeparation.{uK,uK,uV,uV,uV} hSeparation
  have hStructure := cuspidalSigmaLiftStructure_from_selfPair hDiscrete sigmaLiftUniqueness
    sigmaDiscreteSeriesOrbitDecomposition sigmaLiftSelfPairLFactor
  intro p _ S
  let : Finite S.Gal := S.finite_gal
  let : Nontrivial S.Gal := Finite.one_lt_card_iff_nontrivial.mp S.card_prime.one_lt
  obtain ⟨σ₀, hσ₀1⟩ := exists_ne (1 : S.Gal)
  have hσ₀ := isCyclicAlgebra_of_ne_one S hσ₀1
  obtain ⟨Ch, hW, hcert⟩ := exists_weakCyclicBaseChange_sigmaLiftOnSupercuspidals S
    sigmaLiftUniqueness sigmaLiftTwist hDiscrete hFibre hStructure cuspidalSigmaLiftExistence
    cuspidalSigmaLiftConductor hσ₀
  refine ⟨Ch, hW, fun σ hσ1 k π A hA => ?_⟩
  have hσ := isCyclicAlgebra_of_ne_one S hσ1
  obtain ⟨τ, hτ, I, c, hlift, hsupp⟩ := hcert k π A hA
  obtain ⟨_, _, _, _, _, _, hirr, _⟩ := id hsupp
  have hesi := JacquetLanglands.padicSupercuspidalEssentialSquareIntegrability p S.base
    S.base.canonicalTopologicalData (k + 1) (Nat.succ_pos k) A.obj A.obj.representation
    A.property.1 A.property.2
  rw [hσ₀.2.2.2.1] at hlift
  obtain ⟨I', c', hlift'⟩ := sigmaLiftGeneratorIndependence.{uK,uK,uV,max uK uV}
    S.base.Carrier S.top.Carrier σ₀ σ S.degree (k + 1) hσ₀ hσ
    A.obj.representation A.property.2.1 A.property.1 hesi τ.representation hτ hirr I c hlift
  refine ⟨τ, hτ, I', c', ?_, hsupp⟩
  rw [hσ.2.2.2.1]
  exact hlift'

end Langlands.BaseChange
