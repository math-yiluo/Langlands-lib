import Langlands.Covering.KazhdanPatterson.KPFixedCentreAuxiliaryTests
import Langlands.Covering.KazhdanPatterson.KPFixedCentreInverseCoefficient
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveLinear
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralQuotientHaar

/-! # The sign of the trace of a centrally normalized coefficient -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration HarmonicAnalysis
open BaseChange HarishChandraSchwartz
open scoped NNReal

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
  [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
  {χ : Subgroup.center G →* ℂˣ}
  {ν : Measure (G ⧸ Subgroup.center G)} [ν.IsHaarMeasure] [ν.IsInvInvariant]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (m : Measure (Subgroup.center G)) [m.IsHaarMeasure]

/-- A test with positive trace whose central average is an inverse
coefficient of the same representation. -/
def IsKPPositiveSelectingTest (β : Measure G) [β.IsHaarMeasure]
    (p : Measure (Subgroup.center G)) (Ω : Subgroup.center G →* ℂˣ)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (f : SchwartzBruhat G) : Prop :=
  IsKPPositiveWeight (Character.distribution β ρ hρ f) ∧
    IsKPInverseCoefficient ρ (centerAverage p Ω f)

/-- A positive multiple of a normalized coefficient in the central average
has strictly positive trace, also for unrelated choices of the three Haar measures. -/
theorem IsKPNormalizedCoefficient.positive_trace {u : G → ℂ}
    (hu : IsKPNormalizedCoefficient ν π u) (hπ : IsSquareIntegrableModCenter π ν)
    (hiπ : π.IsIrreducible)
    (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (hχ : HasCentralCharacterRep π χ) {f : SchwartzBruhat G} {t : ℂ}
    (ht : IsKPPositiveWeight t) (hf : centerAverage m χ f = t • u) :
    IsKPPositiveWeight (Character.distribution μ π hπ.1 f) := by
  obtain ⟨d,v,ℓ,hd,hℓ,rfl⟩ := hu
  have hsq := (isSquareIntegrableModCentralSubgroup_center_iff π ν).mpr hπ
  obtain ⟨b⟩ := isUnitarizable_of_isSquareIntegrable (Subgroup.center G) le_rfl ν
    hπ.2.choose.acts hcof hsq hiπ
  obtain ⟨w, hw⟩ := b.toSmoothDual_surjective hcof hπ.1 ℓ
  let L := b.toSmoothDual hπ.1.1 v
  have hs (g : G) : star (ℓ.val (π g v)) = L.val (π g⁻¹ w) := by
    rw [← hw]
    change star (b.inner w (π g v)) = b.inner v (π g⁻¹ w)
    rw [← b.invariant g v (π g⁻¹ w), Representation.self_inv_apply]
    exact b.conj_inner_symm (π g v) w
  have hL : L.val w = 1 := by simpa [hℓ] using (hs 1).symm
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center G) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center G) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  have : m.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) :=
      funext fun s => Subtype.ext (Subgroup.mem_center_iff.mp z.property s.val)
    rw [heq, map_mul_left_eq_self]⟩
  let : MeasurableSpace (LeftQuotient (Subgroup.center G)) := borel _
  have : BorelSpace (LeftQuotient (Subgroup.center G)) := ⟨rfl⟩
  obtain ⟨α, hα⟩ := compatibleMeasureExists (Subgroup.center G) hZ μ m
  obtain ⟨c,hc,hm⟩ := hα.exists_smul_eq_map hZ le_rfl ν
  have hχ' : Classification.HasScalarCharacter π (Subgroup.center G).subtype χ := hχ
  let e := normalLeftQuotientHomeomorph (Subgroup.center G)
  have ha (x : V) (l : SmoothDual π) :
      l.val (Hecke.integratedAction μ π hπ.1.1 f x) =
        l.val (((c : ℂ) * t * L.val x) • w) := by
    obtain ⟨s,hs',_,hi⟩ := hd.2 x w l L
    have he : centralCharacterCoefficient hχ' (centerAverage m χ f) (centerAverage_mul m χ f) x l.val =
        fun q => t * (d : ℂ) * s (e q) := by
      funext q
      induction q using Quotient.inductionOn with
      | _ g =>
        rw [centralCharacterCoefficient, descend_mk, hf]
        change t * ((d : ℂ) * star (ℓ.val (π g v))) * l.val (π g x) =
          t * (d : ℂ) * s (QuotientGroup.mk g)
        rw [hs,hs']
        ring
    rw [integratedAction_dual_centerAverage m hχ' hα, he, integral_const_mul,
      ← e.measurableEmbedding.integral_map, hm, integral_smul_nnreal_measure, hi,
      NNReal.smul_def, Complex.real_smul, map_smul, smul_eq_mul]
    have hd0 := Complex.ofReal_ne_zero.mpr hd.1.ne'
    field_simp
  have he : Character.finiteRankIntegratedAction μ π hπ.1 f =
      FiniteRankEnd.rankOne (((c : ℂ) * t) • L.val) w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change Hecke.integratedAction μ π hπ.1.1 f x = ((c : ℂ) * t * L.val x) • w
    apply sub_eq_zero.mp
    apply b.definite
    change (b.toSmoothDual hπ.1.1 _).val _ = 0
    rw [map_sub, ha, sub_self]
  rw [Character.distribution_apply, he, FiniteRankEnd.trace_rankOne,
    LinearMap.smul_apply, smul_eq_mul, hL, mul_one]
  exact (IsKPPositiveWeight.nnreal (pos_iff_ne_zero.mpr hc)).mul ht

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (HasScalarCharacter)
open _root_.MeasureTheory HarmonicAnalysis Hecke
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {n r : ℕ}
local notation "G" => GeneralLinear r F
open private finiteIndex_orderKernel_center from Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrabilityProof
open private ordinary_square square_of_compact from Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchedWindows
attribute [local instance] centralQuotientMeasurableSpace centralQuotientBorelSpace
set_option maxHeartbeats 5200000

theorem IsKPPositiveWeight.natCast {k : ℕ} (hk : k ≠ 0) : IsKPPositiveWeight (k : ℂ) :=
  ⟨k, by exact_mod_cast Nat.pos_of_ne_zero hk, by simp⟩

theorem IsKPPositiveWeight.div {u v : ℂ} (hu : IsKPPositiveWeight u) (hv : IsKPPositiveWeight v) :
    IsKPPositiveWeight (u / v) := by
  rw [div_eq_mul_inv]
  exact hu.mul hv.inv

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) (c : ℤ)
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
local notation "κ" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "T" => CentralTwoCocycle.pointwiseMul κ (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (T)
local notation "Z" => Subgroup.center E
variable (D : LocalSplitData (projection
    (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c)))) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ
    (NormalizedTwoCocycle.Extension (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c))) V)
  (π : Representation ℂ (GeneralLinear r F) W) (Ω : Subgroup.center
    (NormalizedTwoCocycle.Extension (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c))) →* ℂˣ)
  (hl : IsKPCharacterLiftWithCentre hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε Ω ρ π) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)

include hH hr hψ hl hu
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- At the supercuspidal place both selected traces can be made strictly positive. -/
theorem IsKPCharacterLiftWithCentre.positiveSelectingComparison
    (hdiag : ∀ x y : Fin r → Fˣ, (T) (diagonalUnits x, diagonalUnits y) = torusPairing H c x y)
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π GeneralLinear.scalar ω) (ho : IsOpen (ω.ker : Set Fˣ))
    (hε : ∀ a, Ω ⟨inl T a,(T).inl_mem_center a⟩ = ε.val a)
    (hp : ∀ a h, Ω ⟨scalarPowerLift T n a,h⟩ = ω a) (hsc : IsSupercuspidal π) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace E := borel _
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (m : Measure Fˣ) [m.IsHaarMeasure]
      (p : Measure Z) [p.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
      (β : Measure E) [β.IsHaarMeasure]
      (P Q : Prop), ¬Q → ∃ u : KPComparisonPair hn κ H c ε m p ω P Q,
      IsKPPositiveWeight (Character.distribution μ π hsc.1 u.f) ∧
      IsKPPositiveSelectingTest β p Ω ρ hl.2.2.2.2.choose u.ft := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := localSplit_secondCountableTopology T D
  have := LocalFieldTopology.t2Space F
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro _ _ m hm p hν μ hμ β hβ P Q hq
  have : β.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter T D hn) β
  let e := scalarCenterContinuousEquiv (R := F) hr
  let χ := ω.comp e.symm.toMonoidHom
  have hχ : HasCentralCharacterRep π χ := by
    intro z x
    obtain ⟨a,rfl⟩ := e.surjective z
    change π (scalar a) x = (ω (e.symm (e a)) : ℂ) • x
    rw [e.symm_apply_apply, hω]
  have hu' (z) : ‖(χ z : ℂ)‖ = 1 := by
    change ‖(ω (e.symm z) : ℂ)‖ = 1
    rw [← hp _ (scalarPowerLift_mem_center T n hA _)]
    exact hu _
  have htr (z : rootsOfUnity n F) : ω z = 1 := eq_one_of_scalarPowerLift_compatibility T hA
    (fun a => hp a (scalarPowerLift_mem_center T n hA a)) z.val z.property
  have hqc := IsKPCharacterLift.quasicuspidal hζ hn hA H hH hr c hc ψ hψ D ε hl.2 hsc
  have := e.isHaarMeasure_map m
  let : MeasurableSpace (E ⧸ Subgroup.center E) := borel _
  have : BorelSpace (E ⧸ Subgroup.center E) := ⟨rfl⟩
  have : IsClosed (Subgroup.center E : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let ν : Measure (E ⧸ Subgroup.center E) := Measure.haar
  have : ν.IsHaarMeasure := by unfold ν; infer_instance
  have : (ν.map (kpCentralQuotientProjection T)).IsHaarMeasure :=
    isHaarMeasure_map_kpCentralQuotientProjection T D hn (fun a => Subtype.ext a.property) ν
  have hπ := ordinary_square hr hl.2.2.2.1 hsc hχ hu'
  obtain ⟨ha,_⟩ := hl.2.2.2.2
  have hρ : IsSquareIntegrableModCenter ρ ν := by
    let J := (kpDeterminantOrder T).ker
    have : (J ⊔ Subgroup.center E).FiniteIndex := finiteIndex_orderKernel_center T hn hr
    refine square_of_compact J hl.2.1 ha hl.1 hu (fun ℓ v => ?_) ν
    exact hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker T D hn hr (SmoothRep.of ρ ha.1)
      hqc v ℓ.val (isSmoothVector_comp (ρ := ρ.dual) J.subtype continuous_subtype_val ℓ.property)
  obtain ⟨l,_,hconst,hf⟩ := exists_kpOrdinaryWindow μ (m.map e) (ν.map (kpCentralQuotientProjection T))
    hr hl.2.2.2.1 hsc hπ hχ
  obtain ⟨u,hU⟩ := exists_kpNormalizedCoverCoefficient T D hn ν ρ hρ hl.2.1
  let t := kpCoefficientScale F r n c
  obtain ⟨hy,hk,hs,he⟩ := IsKPNormalizedCoefficient.coverWindow T D hn ρ p t u hr hqc Ω hl.1 hu ha.1 hU
  let y := kpCoverWindow T p t u
  have hpair : IsKPCuspWindowPair hn κ H c D ε (m.map e) p χ Ω l y := by
    refine ⟨hconst,hy,hk,hs,?_,?_⟩
    · intro a g
      have ha' : ‖(ε.val a : ℂ)‖ = 1 := by
        apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne n)
        rw [← Units.val_pow_eq_pow_val, ← map_pow, show a ^ n = 1 from Subtype.ext a.property,
          map_one, Units.val_one]
      exact kpCoverWindow_anti T ρ p t u hU a (ε.val a) ha' (hl.2.2.1 a) g
    · unfold y; rw [he]
      exact hl.2.orbital_of_coefficients hζ hr hH hdiag hω htr hπ ν hρ hf hU
  obtain ⟨test,heq,hav⟩ := IsKPCuspWindowPair.comparison hn κ H c hr hζ hH hdiag D ε ω ho Ω hε hp
    m p l y hpair P Q hq
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.nonarchimedeanGroup
  have := kpCentralQuotient_haar_isMulRightInvariant T D hn ν
  have := Langlands.isInvInvariant_of_isMulRightInvariant ν
  have hcof := Aubert.General.compactOpenCofinal_of_nonarchimedean E
  have hav' : centerAverage p Ω test.ft = t • u := hav.trans he
  refine ⟨test,?_,?_,?_⟩
  · have := BaseChange.generalLinear_isMulRightInvariant F r μ
    have := centralQuotient_isInvInvariant F r (ν.map (kpCentralQuotientProjection T))
    rw [heq]
    exact hf.positive_trace μ (m.map e) (hπ _) hl.2.2.2.1
      (Aubert.General.compactOpenCofinal_of_nonarchimedean G) hχ IsKPPositiveWeight.one
      (by rw [one_smul])
  · have ht : IsKPPositiveWeight t := (IsKPPositiveWeight.real
      (kpCharacterLiftConstant_pos F r n c)).div (IsKPPositiveWeight.natCast (NeZero.ne n))
    exact hU.positive_trace β p hρ hl.2.1 hcof hl.1 ht hav'
  · rw [hav']
    exact hU.inverseCoefficient hρ hl.2.1 hcof t

end Langlands.KazhdanPatterson
