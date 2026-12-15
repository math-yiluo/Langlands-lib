import Langlands.Covering.KazhdanPatterson.KPContractingPowerDomain
import Langlands.Covering.KazhdanPatterson.KPPolynomialDomainTransfer
import Langlands.Covering.KazhdanPatterson.KPSmallCentralMatching

/-! # Simultaneous matching on contracting block translates -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula GeneralLinear

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open NormalizedTwoCocycle.Extension (inl projection_inl)
open private test_mem from Langlands.Covering.KazhdanPatterson.KPMatrixPowerTransfer
open private BaseChange.charpoly_separable_of_mem_regularSet from
  Langlands.BaseChange.SemisimpleOrbitalVanishing
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
open TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction)
open HarmonicAnalysis.Distribution (antiGenuineProjection antiGenuineProjection_apply)
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

set_option maxHeartbeats 1400000 in
private theorem domain_matrix_transfer :
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} {ζ : F}, 0 < r → IsPrimitiveRoot ζ n →
    ∀ (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))),
    letI := D.topology
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ φ : SchwartzBruhat σ.Extension,
      (∀ s : GeneralLinear r F, (_root_.Algebra.lmul F _ s.val).IsSemisimple →
        s.val ^ n ∈ closure (conjugationSaturation ((Units.val ∘ projection σ) '' Function.support
          (φ : σ.Extension → ℂ))) → (kpPolynomialRoots F n (s.val ^ n)).Nonempty ∧
        (Even n → ∃ e : ℤˣ, ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = e)) →
      ∃ f : SchwartzBruhat (GeneralLinear r F),
      ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f φ x (kpTwistedStarMap hn κ H c x) := by
  intro F _ _ _ _ _ r n ζ hr hζ hn κ H c D
  let R := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  let := D.topology
  have := D.isTopologicalGroup
  intro σ
  let p := kpTwistedStarMap hn κ H c
  have hc (u : σ.Extension) (z : G) : p (projection σ u * z * (projection σ u)⁻¹) =
      u * p z * u⁻¹ := by
    have he := kpTwistedStarMap_conj hn κ H c (projection σ u⁻¹) z
    change p ((projection σ u⁻¹)⁻¹ * z * projection σ u⁻¹) =
      (sectionMap σ (projection σ u⁻¹))⁻¹ * p z * sectionMap σ (projection σ u⁻¹) at he
    rw [sectionMap_inv_mul_mul_eq_of_projection, map_inv, inv_inv, inv_inv] at he
    exact he
  let : NeZero r := ⟨hr.ne'⟩
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : LocallyCompactSpace G :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)).locallyCompactSpace
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  have : IsSemisimpleRing (Module.End F (Fin r → F)) := IsSemisimpleRing.moduleEnd F _
  have : IsSemisimpleRing R := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
  intro φ hφ
  have hp (s : G) (hs : (_root_.Algebra.lmul F R s.val).IsSemisimple)
      (hpow : s.val ^ n ∈ closure (conjugationSaturation ((Units.val ∘ projection σ) '' Function.support
        (φ : σ.Extension → ℂ)))) : (kpPolynomialRoots F n (s.val ^ n)).Nonempty ∧
      ∃ y, projection σ y = s ^ n ∧
      Tendsto p (𝓝[{z : G | z.val ^ n ∈ regularSet F R}] s) (𝓝 y) := by
    obtain ⟨hrts,hsign⟩ := hφ s hs hpow
    refine ⟨hrts,?_⟩
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨e,he'⟩ := hsign he
      let a := inl σ (kpDeterminantStarCorrection H c s)
      let b := inl σ (kpSignRootOfUnity he e)
      have ht : Continuous (fun z => a * (b * kpNthPowerLift σ n z)) :=
        continuous_const.mul (continuous_const.mul (continuous_kpNthPowerLift σ D hA))
      refine ⟨a * (b * kpNthPowerLift σ n s), ?_, (ht.continuousWithinAt.tendsto).congr' ?_⟩
      · simp only [a, b, map_mul, projection_inl, kpNthPowerLift, map_pow, projection_sectionMap,
          one_mul]
      filter_upwards [self_mem_nhdsWithin, he'.filter_mono nhdsWithin_le_nhds,
        (kpDeterminantStarCorrection_eventually hn H c s).filter_mono nhdsWithin_le_nhds]
        with z hz h1 h2
      change z.val ^ n ∈ regularSet F R at hz
      rw [← Units.val_pow_eq_pow_val] at hz
      have hrz : IsRegularSemisimple (z ^ n) := BaseChange.charpoly_separable_of_mem_regularSet hz
      dsimp only [p]
      rw [kpTwistedStarMap, h2, kpStarMap, dite_eq_left he, h1 hrz]
    · exact ⟨p s, projection_kpTwistedStarMap hn κ H c s,
        (continuous_kpTwistedStarMap_of_odd hn κ H c D ho).continuousWithinAt⟩
  obtain ⟨b,hb,hm⟩ := kpPolynomialDomainTransfer (F := F) (τ := σ) D hζ hn hA
    (Measure.haar : Measure G) p (projection_kpTwistedStarMap hn κ H c) hc φ hp
  exact ⟨⟨_, test_mem n b hb⟩, fun x hx => kpMatrixHecke (D := D) (hm x.val) hx⟩

def KPContractingCentralMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)], 0 < r →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∃ U ∈ 𝓝 (1 : GeneralLinear r F),
      ∀ (B : BlockShape r) (a : Fin B.length → Fˣ), Function.Injective a →
      (∀ i, ∃ b : Fˣ, a i = b ^ 2) → let z := B.blockScalar F a
      ∀ e : Matrix (Fin r) (Fin r) F, IsIdempotentElem e → z.val ∈ _root_.Algebra.adjoin F {e} →
        (z⁻¹ : GeneralLinear r F).val ∈ _root_.Algebra.adjoin F {e} →
        Tendsto (fun j : ℕ => (z.val ^ n) ^ j) atTop (𝓝 e) →
      ∀ K : Subgroup (GeneralLinear r F), IsCompact (K : Set (GeneralLinear r F)) →
        (K : Set (GeneralLinear r F)) ⊆ U → (∀ x ∈ K, Commute x z) →
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ft : SchwartzBruhat σ.Extension),
        (∀ y, ft y ≠ 0 → ∃ u : GeneralLinear r F, ∃ x ∈ K, projection σ y = u * (x*z^n) * u⁻¹) →
        (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
        ∃ f : SchwartzBruhat (GeneralLinear r F),
          PowerTransfer.AveragedMatch hn κ H c ε ((Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ • f.val) ft ∧
          ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft

set_option maxHeartbeats 2200000 in
theorem kpContractingCentralMatching : KPContractingCentralMatchingStatement := by
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH σ hσ D
  let := D.topology
  intro _ _ _ _ μ _
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let : TopologicalSpace (rootsOfUnity n F) := ⊥
  have : DiscreteTopology (rootsOfUnity n F) := ⟨rfl⟩
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  let β := coefficientScalarPower σ H c hA hσ
  obtain ⟨ν, hν, hμ⟩ := kpCoefficientScalarMeasure hr hn σ H c hA hσ D μ
  have hprim := (mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec
  obtain ⟨U,hU,hm⟩ := kpContractingPowerDomain hr hprim hn
  refine ⟨ν,hν,U,hU,?_⟩
  intro B a hd ha z e he' hz hi ht K hK hsub hc ε ft hft hs
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  have hnz : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let b := antiGenuineProjection (inl σ) ε.val ft
  let ψ := N • b
  have he (y : σ.Extension) : ψ y = ∑ a, ft (inl σ a * y) * (ε.val a : ℂ) := by
    change N * antiGenuineProjection (inl σ) ε.val ft y = _
    rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ hnz]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hψ : conjugationSaturation ((Units.val ∘ projection σ) '' Function.support (ψ : σ.Extension → ℂ)) ⊆
      conjugationSaturation ((fun x : GeneralLinear r F => x.val * z.val ^ n) '' K) := by
    intro w hw
    obtain ⟨v,_,⟨y,hy,rfl⟩,rfl⟩ := mem_conjugationSaturation_iff.mp hw
    change ψ y ≠ 0 at hy
    rw [he] at hy
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨u,x,hx,hp⟩ := hft _ (left_ne_zero_of_mul hb)
    rw [map_mul, projection_inl, one_mul] at hp
    refine mem_conjugationSaturation_iff.mpr ⟨v*u,_,⟨x,hx,rfl⟩,?_⟩
    simp only [Function.comp_apply,hp,Units.val_mul,mul_inv_rev,Units.val_pow_eq_pow_val,mul_assoc]
  obtain ⟨f,h⟩ := domain_matrix_transfer hr hprim hn κ H c D ψ (fun s hss hpow =>
    hm B a hd ha e he' hz hi ht K hK hsub hc s hss (closure_mono hψ hpow))
  refine ⟨f,?_,?_⟩
  · have hb : (fun y => N⁻¹ * ∑ a, (ε.val a : ℂ) * ft (inl σ a * y)) =
        fun y => N⁻¹ * ψ y := by
      funext y
      rw [he]
      congr 1
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    unfold PowerTransfer.AveragedMatch
    rw [hb]
    intro x hx ρ hρ hR
    have hy := h x hx ρ hρ hR
    unfold coverOrbitalIntegral at hy ⊢
    rw [orbital_out] at hy ⊢
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [mul_left_comm, hy, mul_left_comm]
  intro ω hω η hε hη
  have hc := ft.continuous
  have hk := ft.hasCompactSupport
  have hsk := hilbertNormResiduePairing_skew hζ hH
  have hrad := hilbertNormResiduePairing_radical hζ hH
  have ho := isOpen_ker_of_scalarPowerLift_compatibility σ hA (ωt := η)
    (fun z => hη z _) D hr hn hω
  have hcont := continuous_of_isOpen_ker_units η ho
  apply kpStarOrbitalAverage hr hn κ H c D μ ω (continuous_of_isOpen_ker_units ω hω) f ψ _
    f.continuous f.hasCompactSupport ψ.continuous ψ.hasCompactSupport h
  intro x hx
  let X := kpTwistedStarMap hn κ H c x
  let φ : Subgroup.center σ.Extension → ℂ := fun z => ft (z.val * X) * (η z : ℂ)
  have hφ : Continuous φ :=
    (hc.comp (continuous_subtype_val.mul continuous_const)).mul (Units.continuous_val.comp hcont)
  have hZ : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hemb : Topology.IsClosedEmbedding (fun z : Subgroup.center σ.Extension => z.val * X) :=
    (Homeomorph.mulRight X).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal
  have hφk : HasCompactSupport φ :=
    (hk.comp_isClosedEmbedding hemb).mul_right (f' := fun z => (η z : ℂ))
  have hφs (z : Subgroup.center σ.Extension) (hz : z ∉ β.range) : φ z = 0 := by
    suffices ht : ft (z.val * X) = 0 by simp [φ, ht]
    by_contra ht
    have hX : X ∈ determinantPowerPreimage σ n := by
      change projection σ (kpTwistedStarMap hn κ H c x) ∈ determinantPowerSubgroup n r F
      rw [projection_kpTwistedStarMap, mem_determinantPowerSubgroup]
      exact ⟨_, (map_pow _ _ _).symm⟩
    have hz' := (determinantPowerPreimage σ n).mul_mem_cancel_right hX |>.mp (hs _ ht)
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n σ H c hσ hr hsk hn hA
      hrad z.property hz'
    apply hz
    refine ⟨(z.val.left, b), Subtype.ext ?_⟩
    change inl σ z.val.left * scalarPowerLift σ n b = z.val
    rw [scalarPowerLift, hb, ← ha, inl_mul_sectionMap]
  change (∫ z, φ z ∂ν) = glCentralAverage μ ω
    (ψ.val ∘ kpTwistedStarMap hn κ H c) x
  rw [hμ φ hφ hφk hφs, glCentralAverage]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hstar : kpTwistedStarMap hn κ H c (scalar z * x) = scalarPowerLift σ n z * X := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact kpTwistedStarMap_scalar_mul_of_even hn heven hζ κ H c hA hH hsk hσ z x
        (kpStarSignScalarLaw_of_regular_pow x heven hx z)
    · exact kpTwistedStarMap_scalar_mul_of_odd hn hodd κ H c hA hσ z x
  have hz (a : rootsOfUnity n F) : φ (β (a, z)) =
      ft (inl σ a * kpTwistedStarMap hn κ H c (scalar z * x)) * (ε.val a : ℂ) * (ω z : ℂ) := by
    let u : Subgroup.center σ.Extension := ⟨inl σ a, σ.inl_mem_center a⟩
    let w : Subgroup.center σ.Extension := ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩
    change ft (inl σ a * scalarPowerLift σ n z * X) * (η (u * w) : ℂ) = _
    rw [map_mul, show η u = ε.val a from hε a, show η w = ω z from hη z _,
      Units.val_mul, hstar, mul_assoc, mul_assoc]
  change (∑ a, φ (β (a, z))) = ψ (kpTwistedStarMap hn κ H c (scalar z * x)) * (ω z : ℂ)
  simp_rw [hz]
  rw [← Finset.sum_mul, he]

#check KPContractingCentralMatchingStatement
end Langlands.KazhdanPatterson
