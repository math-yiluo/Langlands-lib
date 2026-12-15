import Langlands.Covering.KazhdanPatterson.KPTraceSphericalUnit
import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnramifiedPlaceEquivariance
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeComposite
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeUnrestrictedStatement

/-! # Matching at unselected tame places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure GeneralLinear KTheory
namespace KPTraceCoverData
set_option maxRecDepth 3000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)

/-- The unit orbital transfer required at the tame places of these global data. -/
def kpTraceTameUnitTransfer : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n →
    KPUnitHeckeComparison (r+1) (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
      (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property).val

theorem tameUnitTransfer_of_unrestricted (h : KPUnitHeckeUnrestrictedStatement) :
    C.kpTraceTameUnitTransfer := by
  intro p hp
  let E := (HeightOneSpectrum.adicAbv K p).Completion
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let ε := kpFinitePlaceCoefficientCharacter hζ p C.ε.val C.ε.property
  exact h E (r+1) n (kpFinitePlace_residueNormalizedAbsoluteValue_natCast p hp)
    (kpFinitePlace_natCast_ne_zero p) (primitiveRoots_finitePlaceCompletion_nonempty hζ p)
    _ (Or.inr rfl) ε.val ε.property

theorem tameUnitTransfer_of_coprime
    (h : n.Coprime (((Finset.range (r + 1 + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id)) :
    C.kpTraceTameUnitTransfer := by
  intro p hp
  let E := (HeightOneSpectrum.adicAbv K p).Completion
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let ε := kpFinitePlaceCoefficientCharacter hζ p C.ε.val C.ε.property
  exact kpUnitHeckeComposite («F» := E) (r := r+1) h
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast p hp)
    (kpFinitePlace_natCast_ne_zero p) (primitiveRoots_finitePlaceCompletion_nonempty hζ p)
    _ (Or.inr rfl) ε.val ε.property

/-- Unit transfer in the twisted coordinates gives orbital matching of the two
central averages, provided they have both been normalized at the identity. -/
theorem tameUnitMatch (hu : C.kpTraceTameUnitTransfer) (hv : w ∈ kpNumberFieldTamePlaces (K := K) n)
    [MeasurableSpace (Subgroup.center G)] [MeasurableMul (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] [MeasurableMul (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    [IsMulRightInvariant m] [IsMulRightInvariant p]
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    (h : letI := C.topology
         letI := C.group
         IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ)
    (hξ : ∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
      centralIdeleCharacter K χ (kpPlaceIdeleInclusion w z))
    (hη : η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω)
    (hl : centerAverage m ξ (kpTraceLinearTailUnit w) 1 = 1)
    (ht : centerAverage p η (kpTraceTailUnit D C.ε.val w) 1 = 1) :
    kpTraceFiniteMatch C v (centerAverage m ξ (kpTraceLinearTailUnit w))
      (centerAverage p η (kpTraceTailUnit D C.ε.val w)) := by
  let := C.topology
  let := C.group
  let e := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let ω := ξ.comp e.toMonoidHom
  have hlin : IsSphericalCosetFunction I scalar ω 1 1 (centerAverage m ξ (kpTraceLinearTailUnit w)) := by
    let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (placeCompletion K w))) :=
      inferInstanceAs (MeasurableSpace (Subgroup.center G))
    have hlv := kpTraceLinearTailUnit_level (Nat.succ_ne_zero r) w m ξ hl
    dsimp only at hlv
    rw [kpNumberFieldIntegralRings_finite_eq v] at hlv
    exact hlv.spherical scalar e.toMulEquiv (fun _ => rfl) ξ ω (fun _ => rfl)
      (centerAverage_mul m ξ _)
  have hcov := kpTraceTailUnit_level D (Nat.succ_ne_zero r) C.ε.val w hv p η ht
  have hsph := hcov.spherical_average p η (j).symm (C.tameSplit v hv).lift.range
    (C.traceLocalEquiv_level v hv) (Ωᵥ Ω) hη
  exact hu v hv (kpFinitePlace_rootsOfUnity_pow v) c (C.hc w)
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (C.tameSplit v hv) (C.tameSplit_normalized v hv) (Ωᵥ Ω) ω
    (h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property)
    (fun z => (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z _).trans (hξ z).symm)
    _ _ hlin hsph

end KPTraceCoverData
end Langlands.KazhdanPatterson
