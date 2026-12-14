import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticTransfer
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTypeEquivalence
import Langlands.Covering.KazhdanPatterson.KPEllipticStarTest

/-! # Elliptic matching pairs with prescribed traces in a fixed central sector -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection projection_inl inl)
open Classification (HasScalarCharacter)
open HarmonicAnalysis MeasureTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- Multiplier from ordinary traces to covered traces for the star pullback
with Haar measures agreeing on small sheets. -/
def kpTraceTransferFactor (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) (c : ℤ) : ℂ :=
  (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
    ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
local notation "G" => GeneralLinear r F

theorem kpTraceTransferFactor_ne_zero (r : ℕ) (c : ℤ) : kpTraceTransferFactor F r n c ≠ 0 := by
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'))

set_option maxHeartbeats 3200000 in
/-- Fix the Haar measures before choosing the representations or a row.
The ordinary traces are the indicators of a specified covered type on any
set of finitely many covered types. All covered traces are related to the
ordinary traces by the same nonzero multiplier. -/
theorem exists_kpEllipticIndicatorPair [Fintype (rootsOfUnity n F)]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μZ : Measure Fˣ) [μZ.IsHaarMeasure]
      (ν : Measure σ.Extension) [ν.IsHaarMeasure] (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (νZ : Measure (Subgroup.center σ.Extension)),
    νZ.IsHaarMeasure ∧
    ∀ (Ω : Subgroup.center σ.Extension →* ℂˣ), (∀ z, ‖(Ω z : ℂ)‖ = 1) →
    ∀ {I : Type} {V W : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
      (ρ : ∀ i, Representation ℂ σ.Extension (V i)) (π : ∀ i, Representation ℂ G (W i))
      (hat : ∀ i, IsAdmissible (ρ i)) (ha : ∀ i, IsAdmissible (π i)),
      (∀ i, IsKPCharacterLiftWithCentre hn κ H c D ε Ω (ρ i) (π i)) →
      (∀ i, IsEssentiallySquareIntegrable (π i)) →
    ∀ (t : I) (A : Set I), (∃ S : Finset I, ∀ i ∈ A, ∃ j ∈ S, Nonempty ((ρ i).Equiv (ρ j))) →
    ∃ (f : SchwartzBruhat G) (ft : SchwartzBruhat σ.Extension),
      IsEllipticSupported f ∧ Function.support ft ⊆ kpEllipticPowerLocus σ ∧
      (∀ x, f x = kpStarPullback hn κ H c ε ft x) ∧
      (∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft) ∧
      (∀ i, Character.distribution ν (ρ i) (hat i) ft =
        kpTraceTransferFactor F r n c * Character.distribution μ (π i) (ha i) f) ∧
      ∀ i ∈ A, Character.distribution μ (π i) (ha i) f =
        if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0 := by
  intro κ σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro _ _ _ _ μZ _ ν _ ε
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hσ (t u : Fin r → Fˣ) : σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [σ]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  obtain ⟨μ, hμ, htrace⟩ := kpTrace_of_characterLift hn κ H c ε D ν
  obtain ⟨νZ, hνZ, hpair⟩ := kpRegularStarPullbackTest hr hn hζ κ H c hH hσ D μZ
  refine ⟨μ, hμ, νZ, hνZ, ?_⟩
  intro Ω hu I V W _ _ _ _ ρ π hat ha hl hs t A hfin
  obtain ⟨S, hS⟩ := hfin
  have he := hasKPFixedCentreTypeEquivalence_of_lifts hζ hn hA H hH hr c hc ψ hψ D ε Ω hu ρ π hl hs
  obtain ⟨χ, hz⟩ := he.1.1
  obtain ⟨u, hu⟩ := exists_kpAuxiliaryPseudoFamily μ π ha hr (fun i => (hz i).1)
    (fun i => (hz i).2.1) χ (fun i => (hz i).2.2)
  have hroot (i : I) : ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter (π i) GeneralLinear.scalar ω ∧
      ∀ z : rootsOfUnity n F, ω z.val = 1 := by
    obtain ⟨ω, hω⟩ := exists_hasScalarCharacter_generalLinear (π i) (ha i) (hl i).2.2.2.1
    let L : KPGenuineSmoothRep.{0, 0} σ D.topology ε :=
      ⟨SmoothRep.of (ρ i) (hat i).1, (hl i).2.2.1⟩
    have hp := IsKPCharacterLift.scalarPower_of_support hn H c kpGoodRegularSupport
      kpCharacterLocalIntegrability hζ hH hr hc ψ hψ hA D ε Ω L (hl i).2 hω (hl i).1
    exact ⟨ω, hω, fun a => eq_one_of_scalarPowerLift_compatibility σ hA hp a.val a.property⟩
  obtain ⟨g, hg, heg⟩ := exists_kpEllipticPowerTest hn hζ κ H c hr hH hσ ε D ν μ
    (I := S) (fun i => ρ i.1) (fun i => π i.1) (fun i => hat i.1) (fun i => ha i.1)
    (fun i => (hl i.1).2) (fun i => hroot i.1) (u t) (hu.1 t).2
  let C := kpTraceTransferFactor F r n c
  let ft := C • g
  have hft : Function.support ft ⊆ kpEllipticPowerLocus σ := by
    intro y hy
    apply hg
    intro h
    apply hy
    simp [ft, show g y = 0 from h]
  obtain ⟨f, hf, hm⟩ := hpair ε ft (by
    intro y hy
    obtain ⟨h, x, hx⟩ := hft hy
    refine ⟨?_, h.1⟩
    change projection σ y ∈ determinantPowerSubgroup n r F
    rw [hx, mem_determinantPowerSubgroup, map_pow]
    exact ⟨_, rfl⟩)
  have ht (i : I) : Character.distribution ν (ρ i) (hat i) ft =
      C * Character.distribution μ (π i) (ha i) f :=
    htrace _ _ _ _ (hl i).2 ft (fun _ hy => ⟨(hft hy).1.1, (hft hy).2⟩) f hf
  refine ⟨f, ft, ?_, hft, hf, hm, ht, ?_⟩
  · intro z hz
    apply kpTrace_elliptic_of_power (n := n)
    by_contra h
    apply hz
    rw [hf, kpStarPullback, Finset.sum_eq_zero, mul_zero, zero_div]
    intro a _
    suffices ft (inl σ a * kpTwistedStarMap hn κ H c z) = 0 from mul_eq_zero_of_left this _
    by_contra ha'
    apply h
    have hpz : projection σ (kpTwistedStarMap hn κ H c z) = z ^ n := projection_kpTwistedStarMap hn κ H c z
    simpa only [map_mul, projection_inl, one_mul, hpz] using (hft ha').1
  · intro i hi
    obtain ⟨j, hj, hj'⟩ := hS i hi
    obtain ⟨e⟩ := he.2 i j hj'
    rw [← he.equiv_iff, ← hu.2 t i, Character.distribution_eq_of_equiv μ (ha i) (ha j) e]
    apply mul_left_cancel₀ (show C ≠ 0 from kpTraceTransferFactor_ne_zero r c)
    rw [← ht j, show ft = C • g from rfl, map_smul, smul_eq_mul]
    exact congrArg (C * ·) (heg ⟨j, hj⟩)

end Langlands.KazhdanPatterson
