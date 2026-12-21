import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetPowerMatch
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetPowerSupport

/-! # Realizing arbitrary traces with comparison pairs at a free place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis KTheory JacquetLanglands BaseChange
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection inl projection_surjective)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

/-- Every test in the first space has a replacement in the second.
The family of traces is unchanged, with a single scale for the distinguished trace. -/
def HasKPTraceRealization {X Y I : Type} (a : X → ℂ) (b : X → I → ℂ)
    (A : Y → ℂ) (B : Y → I → ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ ∀ x, ∃ y, a x = z * A y ∧ ∀ i, b x i = B y i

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
to realize every covering test, even for an infinite family. -/
theorem HasKPDetPowerTransfer.freeTrace [Fintype (rootsOfUnity n F)] :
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
      HasKPTraceRealization (fun f => Character.distribution ν ρ hρ f)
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
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure μ η).ne'
  obtain ⟨p,hp',hmatch⟩ := HasKPDetPowerTransfer.central hr hn hζ κ H c hH hdiag D m
  let t := Measure.haarScalarFactor q p
  have ht : q = t • p := Measure.isMulLeftInvariant_eq_smul _ _
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure q p).ne'
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  have hnz : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let L := kpMatchedTraceScale F r n c s
  have hL : L ≠ 0 := mul_ne_zero (mul_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'))) hs0
  refine ⟨(t : ℂ)⁻¹ * (L * N⁻¹),mul_ne_zero (inv_ne_zero ht0) (mul_ne_zero hL (inv_ne_zero hnz)),?_⟩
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
  rw [← he ρ hρ lift.1 lift.2.1 hz, mul_assoc, mul_assoc, ← htau, inv_mul_cancel_left₀ ht0]

end Langlands.KazhdanPatterson
