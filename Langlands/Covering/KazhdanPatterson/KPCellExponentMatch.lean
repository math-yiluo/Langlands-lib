import Langlands.Covering.KazhdanPatterson.KPCellLattice
import Langlands.Covering.KazhdanPatterson.KPMatchedTraceProduct

/-! # Comparison of regular-cell exponents on character-lift pairs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory HarmonicAnalysis KTheory JacquetLanglands BaseChange GeneralLinear.BlockShape
open NormalizedTwoCocycle.Extension (projection projection_inl inl inl_injective projection_surjective)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

/-- The sum of the tuple characters of a regular-cell exponent multiset. -/
def kpCellCharacterSum {r : ℕ} (m : Multiset (Fin r → ℂˣ)) (w : StrictWeight r) : ℂ :=
  (m.map (fun z => tupleWeightCharacter z (Multiplicative.ofAdd w.val))).sum

theorem kpCellCharacterSum_injective {r : ℕ} : Function.Injective (kpCellCharacterSum (r := r)) := by
  intro m m' h
  have he := strictWeightCharacterCoefficients_eq (fun _ : StrictWeight r => (1 : ℂ))
    (fun _ => one_ne_zero) (jacquetWeightMultiplicities 1 m).coefficients
    (jacquetWeightMultiplicities 1 m').coefficients (fun w => by
      rw [strictWeightCharacterEvaluation_jacquetWeightMultiplicities,
        strictWeightCharacterEvaluation_jacquetWeightMultiplicities, one_smul, one_mul, one_mul]
      exact congrFun h w)
  apply Multiset.ext.mpr
  intro z
  have hez := DFunLike.congr_fun he (tupleWeightCharacter z)
  simpa only [JacquetWeightMultiplicities.coefficients, Finsupp.mapRange_apply,
    jacquetWeightMultiplicities, pow_one, Multiset.toFinsupp_apply, Nat.cast_inj,
    Multiset.count_map_eq_count' _ _ tupleWeightCharacter_injective] using hez

section Volume

variable {L A : Type} [Group L] [CommGroup A] [Fintype A] [TopologicalSpace L]
  [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
  (σ : CentralTwoCocycle L A) (D : LocalSplitData (projection σ))

/-- The mass of a split subgroup under the pushed measure counts all its sheets. -/
theorem kpMap_liftSubgroup (K : OpenSubgroup L) (hK : K.toSubgroup ≤ D.base.toSubgroup) :
    letI := D.topology
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (ν : Measure σ.Extension) [ν.IsMulLeftInvariant],
    (ν.map (projection σ)).real (K : Set L) =
      (Fintype.card A : ℝ) * ν.real (D.liftSubgroup K : Set σ.Extension) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  intro _ _ ν _
  let U := (D.liftSubgroup K : Set σ.Extension)
  let S := fun a => (fun x => inl σ a * x) ⁻¹' U
  have hU : MeasurableSet U := (D.liftOpenSubgroup K).isOpen.measurableSet
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hax hbx
    apply hab
    apply inl_injective σ
    apply mul_right_cancel (b := x)
    exact D.injOn_projection_liftSubgroup K hax hbx (by simp only [map_mul, projection_inl])
  have he : (projection σ) ⁻¹' (K : Set L) = ⋃ a, S a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := D.exists_projection_eq_of_mem K hK (g := projection σ x) hx
      have hk : y * x⁻¹ ∈ (projection σ).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
      rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
      obtain ⟨a, ha⟩ := hk
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      change inl σ a * x ∈ D.liftSubgroup K
      rwa [ha, inv_mul_cancel_right]
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      have hh := D.projection_mem_of_mem_liftSubgroup K (x := inl σ a * x) ha
      change projection σ x ∈ K
      simpa only [map_mul, projection_inl, one_mul] using hh
  have hm (a) : ν (S a) = ν U :=
    (measurePreserving_mul_left ν (inl σ a)).measure_preimage hU.nullMeasurableSet
  rw [Measure.real, Measure.map_apply D.continuous_projection.measurable K.isOpen.measurableSet,
    he, measure_iUnion hdis (fun a => hU.preimage (measurable_const_mul _)), tsum_fintype]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Measure.real, U]

end Volume

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  {c : ℤ}
  {hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F)}
  {ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "G" => GeneralLinear (r + 1) F
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F
local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0

include hH hψ

set_option maxHeartbeats 2500000 in
/-- On a tame character-lift pair, the multisets of normalized regular-cell
exponents agree, with the power lift already included on the covered side. -/
theorem IsKPCharacterLift.cellExponents [Fintype (rootsOfUnity n F)] (hr : 1 < r+1)
    (h1 : KPMezoAssumptionOne n (r+1) c) (ho : Odd n)
    (hnp : n.Coprime (CharZeroLocalField.residueChar F))
    (ha : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    {ϖ : Fˣ} (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      {τ : Representation ℂ σ.Extension V} {π : Representation ℂ G W},
      IsKPCharacterLift hn κ H c D ε τ π → ∀ (ht : IsAdmissible τ) (hπ : IsAdmissible π),
      kpCoveredCellExponents σ D hn ho hD hnp hϖ τ ht = kpCellExponents hϖ π hπ := by
  intro κ σ D hD ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro V W _ _ _ _ τ π hl ht hπ
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  let ν := (Measure.haar : Measure σ.Extension)
  let η := ν.map (projection σ)
  have : η.IsHaarMeasure := Measure.isHaarMeasure_map ν (projection σ)
    D.continuous_projection (projection_surjective σ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  have hs : kpMatchedTraceScale F (r+1) n c 1 = 1 := by
    rw [kpMatchedTraceScale_eq F hr h1, ha]
    simp
  have hm : (η.real (I : Set G) : ℂ) = (Fintype.card (rootsOfUnity n F) : ℂ) *
      (ν.real (D.liftSubgroup I : Set σ.Extension) : ℂ) := by
    unfold η
    rw [kpMap_liftSubgroup σ D I hD ν, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hm0 : (η.real (I : Set G) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ne_of_gt ((I).isOpen.measure_pos η ⟨1, (I).one_mem⟩))
      ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup F).measure_ne_top).ne'
  apply kpCellCharacterSum_injective
  funext w
  let a := uniformizerDiagonal ϖ w.val
  have hmatch := kpProjectedRegularCellMatch ε.val hn ho hnp κ H c D hD (kpCell_strict hϖ w)
  have htest := kpLiftTrace_of_averagedMatch hζ hH (Nat.succ_pos r) hψ hr h1 D ε ν η 1
    (one_smul _ _).symm (kpProjectedRegularCellTest σ D ε.val a) (kpRegularCellTest a)
    (hmatch.averaged (kpProjectedRegularCellTest_anti σ D ε.val a)) hl ht hπ
  dsimp only [a] at htest
  rw [hs, one_smul, kpProjectedRegularCell_expansion σ D hn ho hD hnp hϖ ε.val τ hl.2.1 w ν ht,
    kpRegularCell_expansion η hϖ π hπ w, ← hm] at htest
  exact mul_left_cancel₀ hm0 htest

end Langlands.KazhdanPatterson
