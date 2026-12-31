import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveLinear
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveExtraction
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Positive local factors for trace transfer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis KTheory JacquetLanglands BaseChange
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection inl projection_surjective)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

theorem IsKPPositiveWeight.pow {z : ℂ} (h : IsKPPositiveWeight z) (k : ℕ) :
    IsKPPositiveWeight (z ^ k) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a ^ k, pow_pos ha k, (Complex.ofReal_pow _ _).symm⟩

theorem IsKPPositiveWeight.scale_mul {z : ℂ} (h : IsKPPositiveWeight z) (x : ℂ) :
    IsKPPositiveScale x (z * x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,rfl⟩

section Star
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" => GeneralLinear r F
local notation "σ" => κ.pointwiseMul (determinantTwist H c)

/-- Star pullback compares traces up to a positive real factor for
arbitrary prescribed Haar measures on the two groups. -/
theorem kpPositiveTrace_of_characterLift [CharZero F] [NeZero n] (D : LocalSplitData (projection σ)) :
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
    ∀ (ν : Measure (σ).Extension) [ν.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure],
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (πt : Representation ℂ (σ).Extension V) (π : Representation ℂ G W)
      (hπt : IsAdmissible πt) (hπ : IsAdmissible π),
      IsKPCharacterLift hn κ H c D ε πt π →
    ∀ (ft : SchwartzBruhat (σ).Extension),
      (∀ y, ft y ≠ 0 → IsRegularSemisimple (projection σ y) ∧ ∃ x : G, projection σ y = x ^ n) →
    ∀ f : SchwartzBruhat G, (∀ x, f x = kpStarPullback hn κ H c ε ft x) →
      IsKPPositiveScale (Character.distribution ν πt hπt ft) (Character.distribution μ π hπ f) := by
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
  intro ν _ μ _ V W _ _ _ _ πt π hπt hπ lift ft hs f hf
  obtain ⟨α,hα,he⟩ := kpTrace_of_characterLift hn κ H c ε D ν
  have hscale : α = Measure.haarScalarFactor α μ • μ := Measure.isMulLeftInvariant_eq_smul _ _
  have ht : Character.distribution α π hπ f =
      (Measure.haarScalarFactor α μ : ℂ) * Character.distribution μ π hπ f := by
    rw [← distribution_smul_measure μ π hπ]
    congr 2
  rw [he πt π hπt hπ lift ft hs f hf, ht, ← mul_assoc]
  apply IsKPPositiveScale.symm
  apply IsKPPositiveWeight.scale_mul
  exact (((IsKPPositiveWeight.real (AbsoluteValue.pos _ hn)).pow r).mul
    (IsKPPositiveWeight.real (kpCharacterLiftConstant_pos F r n c)).inv).mul
    (IsKPPositiveWeight.nnreal (Measure.haarScalarFactor_pos_of_isHaarMeasure α μ))

end Star

/-- All indexed traces are unchanged and the distinguished trace is
rescaled by a fixed positive real number. -/
def HasKPPositiveTraceRealization {X Y I : Type} (a : X → ℂ) (b : X → I → ℂ)
    (A : Y → ℂ) (B : Y → I → ℂ) : Prop :=
  ∃ z : ℂ, IsKPPositiveWeight z ∧ ∀ x, ∃ y, a x = z * A y ∧ ∀ i, b x i = B y i

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0
include hH hr hψ in
/-- In a fixed genuine sector, transfer on determinant powers suffices
to realize every covering test with positive distinguished scale. -/
theorem HasKPDetPowerTransfer.positiveFreeTrace [Fintype (rootsOfUnity n F)] :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    haveI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (η : Measure (GeneralLinear r F)) [η.IsHaarMeasure],
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ]
      (m : Measure Fˣ) [m.IsHaarMeasure]
      (q : Measure (Subgroup.center σ.Extension)) [q.IsHaarMeasure]
      (ω : Fˣ →* ℂˣ) (Ω : Subgroup.center σ.Extension →* ℂˣ) (P Q : Prop),
      IsOpen (ω.ker : Set Fˣ) → ¬P → ¬Q → HasKPDetPowerTransfer hn κ H c D ε →
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ σ.Extension V) (τ : Representation ℂ (GeneralLinear r F) W)
      (hρ : IsAdmissible ρ) (hτ : IsAdmissible τ),
      IsKPCharacterLift hn κ H c D ε ρ τ → HasScalarCharacter ρ (Subgroup.center σ.Extension).subtype Ω →
    ∀ {I : Type} {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
      (π : ∀ i, Representation ℂ σ.Extension (U i)) (hπ : ∀ i, IsAdmissible (π i)),
      (∀ i, (π i).IsIrreducible) → (∀ i a v, π i (inl σ a) v = (ε.val a : ℂ) • v) →
      (∀ i, HasScalarCharacter (π i) (Subgroup.center σ.Extension).subtype Ω) →
      HasKPPositiveTraceRealization (fun f => Character.distribution ν ρ hρ f)
        (fun f i => Character.distribution ν (π i) (hπ i) f)
        (fun y : KPComparisonPair hn κ H c ε m q ω P Q => Character.distribution η τ hτ y.f)
        (fun y i => Character.distribution ν (π i) (hπ i) y.ft) := by
  intro κ σ hdiag D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro ν _ η _ _ _ m _ q _ ω Ω P Q hω hp hq hm V W _ _ _ _ ρ τ hρ hτ lift hz
    I U _ _ π hπ hi hg hcπ
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  have hZ : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center σ.Extension) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center σ.Extension) :=
    _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μ := ν.map (projection σ)
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_map ν (projection σ) D.continuous_projection
    (projection_surjective σ) (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  let s := Measure.haarScalarFactor μ η
  have hs : μ = s • η := Measure.isMulLeftInvariant_eq_smul _ _
  obtain ⟨p,hp',hmatch⟩ := HasKPDetPowerTransfer.central hr hn hζ κ H c hH hdiag D m
  let t := Measure.haarScalarFactor q p
  have ht : q = t • p := Measure.isMulLeftInvariant_eq_smul _ _
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  let L := kpMatchedTraceScale F r n c s
  have hL : IsKPPositiveWeight L := ((IsKPPositiveWeight.real
    (kpCharacterLiftConstant_pos F r n c)).inv.mul
    ((IsKPPositiveWeight.real (AbsoluteValue.pos _ hn)).pow r)).mul
    (IsKPPositiveWeight.nnreal (Measure.haarScalarFactor_pos_of_isHaarMeasure μ η))
  have ht0 : IsKPPositiveWeight (t : ℂ) :=
    IsKPPositiveWeight.nnreal (Measure.haarScalarFactor_pos_of_isHaarMeasure q p)
  have hnz : IsKPPositiveWeight N := ⟨Fintype.card (rootsOfUnity n F),
    by exact_mod_cast Fintype.card_pos, by simp [N]⟩
  refine ⟨(t : ℂ)⁻¹ * (L * N⁻¹),ht0.inv.mul (hL.mul hnz.inv),?_⟩
  intro x
  obtain ⟨u,hu,he⟩ := exists_kpDetPowerTest hζ hn hA H hH hr c hc ψ hψ D ν ε Ω x
  let v := (t : ℂ) • u
  have hv (y) (hy : v y ≠ 0) : y ∈ determinantPowerPreimage σ n := hu _ (right_ne_zero_of_mul hy)
  obtain ⟨f,hf,hcent⟩ := hmatch ε hm v hv
  have hcomp : AreKPCentralAverageMatching hn κ H c ε m q ω f u := by
    intro χ hε hχ g hreg
    have hsame : centerAverage p χ v = centerAverage q χ u := by
      rw [ht, ← kpTrace_centerAverage_rescale]; rfl
    rw [← hsame]
    exact hcent ω hω χ hε hχ g hreg
  refine ⟨⟨f,u,hcomp,fun h => (hp h).elim,fun h => (h.elim hp hq).elim,fun h => (hq h).elim⟩,
    ?_,fun i => (he (π i) (hπ i) (hi i) (hg i) (hcπ i)).symm⟩
  have hvan (y) (hy : y ∈ kpGoodRegularNonpowers σ) : v y = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp (kpGoodRegularNonpowers.disjoint_det hζ hH hr hψ hdiag) hy (hv y hne)
  have htau := kpLiftTrace_of_powerMatch hζ hH hr hψ D ε ν η s hs v (N⁻¹ • f) hf hvan lift hρ hτ
  change Character.distribution ν ρ hρ x = (t : ℂ)⁻¹ * (L * N⁻¹) * Character.distribution η τ hτ f
  unfold v at htau
  simp only [map_smul, smul_eq_mul] at htau
  rw [← he ρ hρ lift.1 lift.2.1 hz, mul_assoc, mul_assoc, ← htau, inv_mul_cancel_left₀ ht0.ne_zero]

end Langlands.KazhdanPatterson
