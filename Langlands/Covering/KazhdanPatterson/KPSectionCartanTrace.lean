import Langlands.Covering.KazhdanPatterson.KPSectionSpectrum
import Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel

/-! # Spherical traces of compact Cartan tests on the tame cover -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData BaseChange CharZeroLocalField
open Hecke.TestFunction HarmonicAnalysis HarmonicAnalysis.Distribution
open Hecke.HeckeAlgebra.Corner (doubleCoset)
open scoped Classical
open private section_compatible from Langlands.Covering.KazhdanPatterson.KPSectionSpectrum
open private distribution_eq_zero_of_fixed_subsingleton from Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]

theorem kpDistribution_doubleCosetIndicator (μ : Measure G) [μ.IsHaarMeasure]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (hd : Module.finrank ℂ (fixedVectors π U.toSubgroup) = 1) (g : G) :
    Character.distribution μ π hπ (doubleCosetIndicator U hU g) =
      (μ.real (U : Set G) : ℂ) * kpSphericalCornerCharacter μ π hπ U hU hd (doubleCoset U hU μ g) := by
  change _ = _ * Character.distribution μ π hπ ((μ.real (U : Set G) : ℂ)⁻¹ • doubleCosetIndicator U hU g)
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ U hU)]
end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm)
  (b : SphericalDominantExponents r)
local notation "a₀" => uniformizerDiagonal ϖ b.val

/-- The linear Cartan sum with its half modulus factor, at a specified tuple. -/
def kpSectionCartanValue (z : Fin (r+1) → ℂˣ) : ℂ :=
  let M := linearSphericalModel hϖ (kpTupleCentralCharacter E e z) (kpTupleCentralCharacter_integral E e he he' z)
  (kpDiagonalHalfModulus F a₀ : ℂ) * M.cartanSum b (kpLatticeCharacter z * M.latticeModulus)

/-- The Cartan value obtained from a chosen ordering of the parameter and
extended by zero to the nonspherical case. -/
def kpSectionCartanSpectrum (t : Option (Eigenvalues (r+1))) : ℂ :=
  t.elim 0 fun s => kpSectionCartanValue hϖ E e he he' b (Eigenvalues.ofTuple_surjective (r+1) s).choose

variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
local notation "K" => kpLiftOpenSubgroup σ D
local notation "κ" => isCompact_kpLiftOpenSubgroup hD
local notation "Z" => Subgroup.center σ.Extension
local notation "g₀" => sectionMap σ (diagonalUnits (a₀ ^ n))

variable [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)

include hζ hn1 hH in
private theorem section_cartan_series {z : Fin (r+1) → ℂˣ} {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    let ρ := (P.principalSeries hn).obj.representation
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ),
      ∀ (χt : Z →* ℂˣ), (∀ a v, ρ ((Z).subtype a) v = (χt a : ℂ) • v) →
      ∀ (hd : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1),
      (kpDiagonalHalfModulus F (a₀ ^ n) : ℂ) *
        kpSphericalCornerCharacter μ ρ ha K κ hd (doubleCoset K κ μ g₀) =
          kpSectionCartanValue hϖ E e he he' b z := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro ρ _ _ μ _ ha χt hχ hd
  obtain ⟨f, hf⟩ := (KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σ D hn H c hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P hP.1).exists
  have hf0 : f.val ≠ 0 := by
    intro h
    have h1 : P.scalarAtIdentity hn f.val = 1 := hf
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hε (a) : χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hf0 ((hχ _ f).symm.trans ((P.principalSeries hn).property a f)))
  have hunr (a : Subgroup.center σ.Extension) (ha : a.val ∈ D.lift.range) : χt a = 1 :=
    Units.ext (smul_left_injective ℂ hf0 ((hχ a f).symm.trans
      ((show ρ a.val f = f from f.property ⟨_, ha⟩).trans (one_smul ℂ f.val).symm)))
  let N := kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr
  obtain ⟨hw, hv⟩ := IsKPTameTupleSeries.scalarValue_eq_sphericalVector hD hζ hn1 hA H c hH hσ
    hϖ χt hε hunr E e he he' hP f f.property (fun a => hχ a f) hf
  let w := kpLatticeCharacter z * N.latticeModulus
  have hval (g) : P.scalarAtIdentity hn (ρ g f) = N.sphericalVector w g :=
    (P.scalarAtIdentity_action (hn := hn) g f).trans (congrFun hv g)
  have hc := N.cornerCharacter_eq_cartanSum b K (range_kpSphericalIntegralLift hD) ρ
    f (P.scalarAtIdentity hn) w hval μ κ ha hd hf
  have hz : kpLatticeCharacter z (ofAdd 1) = kpTupleCentralCharacter E e z ϖ := by
    rw [kpTupleCentralCharacter, kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1)
      (ord_eq_one_of_isUniformizingElement hϖ), zpow_one]
  have hs := kpTame_cartanSum_eq hD hζ hn1 hA H c hH hσ hϖ χt hε hunr
    (kpTupleCentralCharacter E e z) (kpTupleCentralCharacter_integral E e he he' z) z hz hw b
  change kpSphericalCornerCharacter μ ρ ha K κ hd (doubleCoset K κ μ g₀) = _ at hc
  unfold kpSectionCartanValue
  dsimp only at hs ⊢
  rw [hc, ← hs, ← mul_assoc, mul_div_cancel₀ _ (kpDiagonalHalfModulus_ne_zero _)]

variable (hnp : n.Coprime (residueChar F)) (hgen : HasKPStandardGenerators F r ϖ)
  (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)
local notation "ρ" => X.obj.representation
local notation "d" => Module.finrank ℂ (fixedVectors ρ D.lift.range)

include hζ hn1 hA hH hσ hnp hgen in
theorem kpSectionCoverCartanValue (z : Fin (r+1) → ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hX : X.obj.IsAdmissible) (hd : d = 1),
      X.obj.IsIrreducible → kpCoverStandardParameter σ μ K κ ϖ ρ hX hd E = Eigenvalues.ofTuple z →
      (kpDiagonalHalfModulus F (a₀ ^ n) : ℂ) *
        kpSphericalCornerCharacter μ ρ hX K κ hd (doubleCoset K κ μ g₀) =
          kpSectionCartanValue hϖ E e he he' b z := by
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
  let Y := P.principalSeries hn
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
  rw [hh]
  exact section_cartan_series hϖ E e he he' b hD hζ hn1 hA H c hH hσ hP μ hY ω hω' hd'

omit [NeZero n] in
/-- Compact anti-genuine Cartan test with the half modulus of the powered
representative and the unaveraged sum over the covering kernel. -/
def kpSectionCoverCartanTest [Fintype (rootsOfUnity n F)] (η : rootsOfUnity n F →* ℂˣ)
    (a : Fin (r+1) → Fˣ) : letI := D.topology; SchwartzBruhat σ.Extension := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  exact (Fintype.card (rootsOfUnity n F) : ℂ) • antiGenuineProjection (inl σ) η
    ((kpDiagonalHalfModulus F (a ^ n) : ℂ) • doubleCosetIndicator K κ (sectionMap σ (diagonalUnits (a ^ n))))

include hζ hn1 hA hH hσ hnp hgen in
theorem kpSectionCoverCartanTrace [Fintype (rootsOfUnity n F)] :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hX : X.obj.IsAdmissible), X.obj.IsIrreducible →
      Character.distribution μ ρ hX (kpSectionCoverCartanTest hD ε.val a₀) =
        (Fintype.card (rootsOfUnity n F) : ℂ) * (μ.real (D.lift.range : Set σ.Extension) : ℂ) *
          kpSectionCartanSpectrum hϖ E e he he' b (kpSectionSpectrum hD E X ϖ μ hX) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hX hi
  rw [kpSectionCoverCartanTest, map_smul, smul_eq_mul,
    distribution_antiGenuineProjection μ ρ hX (inl σ) ε.val X.property, map_smul, smul_eq_mul]
  unfold kpSectionSpectrum
  by_cases hs : fixedVectors ρ D.lift.range ≠ ⊥
  · have hd := kpTameSphericalFixedLine hD hζ hn1 hA H c hH hσ ε ρ hX hi X.property hs
    let s := kpCoverStandardParameter σ μ K κ ϖ ρ hX hd E
    have hv := kpSectionCoverCartanValue hϖ E e he he' b hD hζ hn1 hA H c hH hσ hnp hgen X
      _ μ hX hd hi (Eigenvalues.ofTuple_surjective (r+1) s).choose_spec.symm
    rw [dite_eq_left hd, kpDistribution_doubleCosetIndicator μ ρ hX K κ hd,
      mul_left_comm (kpDiagonalHalfModulus F (a₀ ^ n) : ℂ), hv, mul_assoc]
    rfl
  · have h0 : d = 0 := by rw [not_ne_iff.mp hs, finrank_bot]
    have hu : ¬ Nontrivial (fixedVectors ρ D.lift.range) := by
      rw [not_ne_iff.mp hs, not_nontrivial_iff_subsingleton]
      infer_instance
    have hz := distribution_eq_zero_of_fixed_subsingleton μ ρ hX («K» := K) (doubleCosetIndicator_mem K κ g₀) hu
    rw [hz]
    simp [h0, kpSectionCartanSpectrum]

end Langlands.KazhdanPatterson
