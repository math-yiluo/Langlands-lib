import Langlands.Covering.KazhdanPatterson.KPSectionStandardCharacter
import Langlands.Covering.KazhdanPatterson.KPSectionSphericalCount
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSeries
import Langlands.Covering.KazhdanPatterson.KPSphericalCellCount

/-! # The spherical spectrum detected by the section exponents -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData BaseChange CharZeroLocalField
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)

local notation "Z" => Subgroup.center σ.Extension
local notation "K" => kpLiftOpenSubgroup σ D
local notation "κ" => isCompact_kpLiftOpenSubgroup hD
local notation "ρ" => X.obj.representation
local notation "d" => Module.finrank ℂ (fixedVectors ρ D.lift.range)

omit [NeZero n] in
/-- The standard parameter when the integral fixed space is a line. -/
def kpSectionSpectrum (ϖ : Fˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure], X.obj.IsAdmissible → Option (Eigenvalues (r+1)) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hX
  exact if hd : d = 1 then some (kpCoverStandardParameter σ μ K κ ϖ ρ hX hd E) else none

omit [NeZero n] in
include he he' hϖ in
private theorem section_central_value (z : Fin (r+1) → ℂˣ) :
    standardHeckeScalar E (Eigenvalues.ofTuple z) (Fin.last (r+1)) =
      (kpTupleCentralCharacter E e z ϖ : ℂ) := by
  have hu := kpTupleCentralCharacter_integral E e he he' z
  have hz : kpLatticeCharacter z (ofAdd 1) = kpTupleCentralCharacter E e z ϖ := by
    rw [kpTupleCentralCharacter, kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1)
      (ord_eq_one_of_isUniformizingElement hϖ), zpow_one]
  have hq := (LocalField.residueCardinality_eq e he he').trans
    E.canonicalTopologicalData.general_residueCardinality_eq
  rw [← kpLinearStandardValue_eq hϖ _ hu E hq z hz]
  simp [kpLinearStandardValue]

omit [NeZero n] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem tuple_centre_eq (z : Fin (r+1) → ℂˣ) (a : Fˣ) :
    kpTupleCentralCharacter E e z a = kpTupleCharacter (fun i => kpTransportCharacter E e (z i)) (fun _ => a) := by
  change kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1)) a = ∏ i, kpTransportCharacter E e (z i) a
  change kpLatticeCharacter z (ofAdd 1) ^ E.canonicalTopologicalData.ord (e.symm a) =
    ∏ i, z i ^ E.canonicalTopologicalData.ord (e.symm a)
  simp [kpLatticeCharacter, Finset.prod_zpow]

omit [NeZero n] in
include he he' hϖ hσ in
private theorem section_compatible (ω : Z →* ℂˣ) (z : Fin (r+1) → ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hX : X.obj.IsAdmissible) (hd : d = 1),
      (∀ a v, ρ ((Z).subtype a) v = (ω a : ℂ) • v) →
      kpCoverStandardParameter σ μ K κ ϖ ρ hX hd E = Eigenvalues.ofTuple z →
      IsKPTameTupleCentre E e σ D hA ε z ω := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hX hd hω hz
  have : Nontrivial (fixedVectors ρ D.lift.range) := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ D.lift.range)
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hε (a) : ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hx' ((hω _ x).symm.trans (X.property a x)))
  have hu (a : Z) (ha : a.val ∈ D.lift.range) : ω a = 1 :=
    Units.ext (smul_left_injective ℂ hx' ((hω a x).symm.trans
      ((show ρ a.val x = x from x.property ⟨_, ha⟩).trans (one_smul ℂ x.val).symm)))
  refine ⟨hε, hu, ?_⟩
  let α := kpScalarPowerCharacter σ hA hσ ω
  have hv : α ϖ = kpTupleCentralCharacter E e z ϖ := by
    apply Units.ext
    rw [← section_central_value hϖ E e he he' z, ← hz,
      kpCoverStandardParameter_spec σ μ K κ ϖ ρ hX hd E, kpCoverStandardTest_last σ μ K κ ϖ]
    have hc : ∀ a g, Commute ((Z).subtype a) g := fun a g => (Subgroup.mem_center_iff.mp a.property g).symm
    exact (kpSphericalCornerCharacter_central μ K κ hc ρ hX hd hω
      ⟨_, scalarPowerLift_mem_center σ n hA ϖ⟩).symm
  intro a
  rw [← tuple_centre_eq E e z a]
  change α a = _
  obtain ⟨l, u, hunit, rfl⟩ := exists_zpow_mul_unit hϖ a
  have hs : scalar u ∈ Conductor.integralSubgroup (FML.ringOfIntegers F) r := by
    rw [integralSubgroup_eq_entrywise, ← diagonalUnits_const_eq_scalar]
    exact (diagonalUnits_mem_integralSubgroup_iff _).mpr fun _ =>
      (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) u).mpr hunit
  rw [map_mul, map_mul, map_zpow, map_zpow, hv,
    kpSphericalLinearCharacter_unramified hD hA ω α hu (fun _ => rfl) u hs,
    kpTupleCentralCharacter_integral E e he he' z u hs]

variable (hnp : n.Coprime (residueChar F)) (hgen : HasKPStandardGenerators F r ϖ)

include hϖ he he' hζ hn1 hA hH hgen hnp in
/-- Every spherical irreducible with parameter represented by `z` occurs in a
canonical tame series whose power section has precisely these coordinates. -/
theorem exists_kpSectionSeries (z : Fin (r+1) → ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hX : X.obj.IsAdmissible) (hd : d = 1),
      X.obj.IsIrreducible → kpCoverStandardParameter σ μ K κ ϖ ρ hX hd E = Eigenvalues.ofTuple z →
      ∃ P : KPPrincipalSeriesCharacter σ D ε, P.IsCanonicalTame σ D c ∧ P.sectionTuple H c hσ ϖ = z ∧
        X.obj.IsSubquotient (P.principalSeries hn).obj := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hX hd hi hz
  obtain ⟨ω, _, hω⟩ := (admissibleSchur_centralCharacter ρ hX hi).exists
  have hc := section_compatible hD hA H c hσ hϖ E e he he' X ω z μ hX hd hω hz
  have htame : (n : 𝓀[F]) ≠ 0 := fun h =>
    (residueChar_prime F).coprime_iff_not_dvd.mp hnp.symm
      ((CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F]) n).mp h)
  obtain ⟨P, hcan, hp, hw⟩ := exists_kpTameTupleCharacter_withCentre σ H c hA hσ D hn hD
    (Nat.succ_pos r) hζ hH ω (fun i => kpTransportCharacter E e (z i)) (by
      intro i x hx
      rw [kpTransportCharacter_apply_ord E e he he' _ _ (m := 0), zpow_zero]
      exact FML.ord_unitGroup F x hx) hc.2.1 hc.2.2 htame ε hc.1
  have hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P := ⟨hcan, hp⟩
  refine ⟨P, hcan, ?_, ?_⟩
  · funext i
    have heq := IsKPTameTupleSeries.on_lattice hA H c hσ E e he he' hP
      (ord_eq_one_of_isUniformizingElement hϖ) (ofAdd (Pi.single i 1))
    refine heq.trans ?_
    simp [kpLatticeCharacter, Pi.single_apply]
  · let Y := P.principalSeries hn
    have hY := P.isAdmissible_principalSeries hn
    have hω' := P.hasScalarCharacter_of_centre σ D hn ε ω hw
    have hd' : Module.finrank ℂ (fixedVectors Y.obj.representation D.lift.range) = 1 :=
      Module.rank_eq_one_iff_finrank_eq_one.mp
        (KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one σ D hn H c hA hσ
          (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P P hcan rfl)
    have hz' := IsKPTameTupleSeries.standardParameter_of_centre hϖ hD hζ hn1 hA H c hH hσ E e he he'
      hP μ hY ω hω' hd'
    have hh := kpSectionCornerCharacter_eq hϖ hD hζ hn1 hA H c hH hσ ε ρ Y.obj.representation
      hgen ω hω hω' μ hX hY X.property hd hd' E (hz.trans hz'.symm)
    exact Hecke.isSubquotient_of_sphericalCornerCharacter_eq Y.obj X.obj μ K κ hY hX hi hd' hd hh.symm

include he he' hζ hn1 hA hH hgen in
/-- In antitone norm order the multiplicity is the Weyl stabilizer size at
the spherical spectrum, and is zero for every other spectrum. -/
theorem kpSectionCellCount_eq [Fintype (rootsOfUnity n F)] (z : Fin (r+1) → ℂˣ)
    (ho : Antitone fun i => ‖(z i : ℂ)‖) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hX : X.obj.IsAdmissible),
      X.obj.IsIrreducible →
      kpSectionCellCount hD H c hσ hnp hϖ.1 X.obj hX z =
        if kpSectionSpectrum hD E X ϖ μ hX = some (Eigenvalues.ofTuple z)
        then kpWeylCount z else 0 := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hX hi
  by_cases hs : fixedVectors ρ D.lift.range ≠ ⊥
  · have hd := kpTameSphericalFixedLine hD hζ hn1 hA H c hH hσ ε ρ hX hi X.property hs
    let s := kpCoverStandardParameter σ μ K κ ϖ ρ hX hd E
    have hc (w : Fin (r+1) → ℂˣ) (hw : s = Eigenvalues.ofTuple w) :
        kpSectionCellCount hD H c hσ hnp hϖ.1 X.obj hX z = (weylTupleMultiset w).count z := by
      obtain ⟨P, hcan, ht, hsub⟩ := exists_kpSectionSeries hD hζ hn1 hA H c hH hσ hϖ E e he he'
        X hnp hgen w μ hX hd hi hw
      rw [kpSectionCellCount_spherical hD H c hσ hnp hζ hH hn1 hϖ ε P hcan z ho X.obj hX hsub hs, ht]
    unfold kpSectionSpectrum
    rw [dite_eq_left hd]
    by_cases hm : s = Eigenvalues.ofTuple z
    · rw [ite_eq_left (congrArg some hm)]
      exact hc z hm
    · obtain ⟨w, hw⟩ := Eigenvalues.ofTuple_surjective (r+1) s
      rw [ite_eq_right (mt Option.some.inj hm), hc w hw.symm]
      apply Multiset.count_eq_zero.mpr
      intro hz
      obtain ⟨u, _, hu⟩ := Multiset.mem_map.mp hz
      exact hm (by rw [← hu, Eigenvalues.ofTuple_reindex, hw])
  · have h0 : d = 0 := by rw [not_ne_iff.mp hs, finrank_bot]
    have hv := kpSectionCellCount_vanish hD H c hσ hnp hζ hH hn1 hϖ ε z ho X.obj hX X.property h0
    simpa [kpSectionSpectrum, h0] using hv

end Langlands.KazhdanPatterson
