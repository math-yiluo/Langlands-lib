import Langlands.Covering.KazhdanPatterson.KPTraceWordIntegral
import Langlands.Covering.KazhdanPatterson.KPDiscreteWordTrace

/-! # Hecke products acting on the covering tensor integral -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Filter Global HarmonicAnalysis KTheory
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction

variable {W : Type} {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (f : ∀ w, Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))

/-- The local functions used by the successive factors of `kpHeckeProduct`. -/
def kpTraceCornerTest (w : W) : SchwartzBruhat (G w) :=
  Hecke.HeckeAlgebra.toTestFunction (ν w)
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (ν w) (U w) (hU w) (f w))

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  {σ : RationalGL K r →* D.cocycle.Extension}
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ)
  [IsFiniteMeasure δ] (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
local notation "H" => Lp ℂ 2 δ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => kpSplitCentreQuotientAction D δ hδ
local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA
local notation "B" => kpTraceCornerTest ν U hU f

include hσ in
theorem kpHeckeProduct.integral [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    (i : W → KTheory.NumberFieldPlace K) (p : ∀ w, G w → (D.localCocycle (i w)).Extension)
    (j : ∀ w, G w →* E) (hj : ∀ w, Continuous (j w))
    (he : ∀ w, ⇑(j w) = D.localEmbedding (i w) ∘ p w)
    (hc : ∀ w x, Continuous fun g => kpL2RightAction δ hδ (j w g) x)
    {χ : A →* ℂˣ} {u : ∀ v, (D.localCocycle v).Extension → ℂ}
    (hu : D.IsGenuineLocalFactors χ u) (hk : Continuous (D.restrictedTensor u))
    (hK : HasCompactSupport (D.restrictedTensor u)) (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
    (ρ : Measure (Subgroup.center M)) [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center M →* ℂˣ} (hψ : Continuous ψ) {a : Subgroup.center M → ℂ}
    {Λ : Subgroup (Subgroup.center M)} (ha : kpTraceCutoff Λ a)
    {T : H →L[ℂ] H} (hT : ∀ x, T x = ∫ m, kpTraceSplitCut d α c ρ ψ a
      (D.restrictedTensor u) m • R m x ∂μ) (l : List W) (x : H) :
    (kpHeckeProduct hδ ν j hc U hU f l ∘L T) x = ∫ m, kpTraceSplitCut d α c ρ ψ a
      (D.restrictedTensor (kpTraceInsertWordAt ν i p (fun w => ⇑(B w)) l u)) m • R m x ∂μ := by
  let := D.adelic_isTopologicalGroup hOpen
  let := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let : SecondCountableTopology ℝ≥0ˣ :=
    (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have hZ : IsClosed (Subgroup.center M : Set M) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace (Subgroup.center M) := hZ.locallyCompactSpace
  let : SecondCountableTopology (Subgroup.center M) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hn (m : M) (y : H) : ‖R m y‖ = ‖y‖ := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
    exact (kpL2RightTranslate δ hδ g).norm_map y
  have hx : Continuous fun m => R m x := by
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact continuous_kpL2RightAction_orbit hδ hσ hOpen hπ hr hA x
  let P (w : W) := kpLocalHeckeOperator hδ (ν w) (j w) (hc w) (B w)
  have hP (w : W) (y : H) : P w y = ∫ z, B w z • R (d (j w z)).2 y ∂ν w := by
    simp only [kpTraceCoverSplit_apply]
    rfl
  rw [ContinuousLinearMap.comp_apply,hT,kpTraceInsertWordAt.tensor ν i p _ hu,
    ← show (fun w => ⇑(j w)) = (fun w => D.localEmbedding (i w) ∘ p w) from funext he]
  exact (kpTraceInsertWord.integral d α c ρ ν μ R hn x hx hψ ha hj
    (fun w => (B w).continuous) (fun w => (B w).hasCompactSupport) hk hK P hP l).symm

variable [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
    {m : ℕ}
    (F : ∀ w, Fin (m + 2) → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
local notation "L" => W × Fin (m + 2) × Bool

/-- Read each letter as a test in the prescribed corner, taking the involution
when its Boolean flag is set. -/
def kpTraceWordTest (t : L) : SchwartzBruhat (G t.1) :=
  kpTraceCornerTest (W := L) (G := fun s => G s.1) (fun s => ν s.1) (fun s => U s.1)
    (fun s => hU s.1) (fun s => if s.2.2 then star (F s.1 s.2.1) else F s.1 s.2.1) t

include hσ in
theorem kpDiscreteWordOperator.eq_of_integral
    (i : W → KTheory.NumberFieldPlace K) (p : ∀ w, G w → (D.localCocycle (i w)).Extension)
    (j : ∀ w, G w →* E) (hj : ∀ w, Continuous (j w))
    (he : ∀ w, ⇑(j w) = D.localEmbedding (i w) ∘ p w)
    (hc : ∀ w x, Continuous fun g => kpL2RightAction δ hδ (j w g) x)
    {χ : A →* ℂˣ} {u : ∀ v, (D.localCocycle v).Extension → ℂ}
    (hu : D.IsGenuineLocalFactors χ u) (hk : Continuous (D.restrictedTensor u))
    (hK : HasCompactSupport (D.restrictedTensor u)) (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
    (ρ : Measure (Subgroup.center M)) [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center M →* ℂˣ} (hψ : Continuous ψ) {a : Subgroup.center M → ℂ}
    {Λ : Subgroup (Subgroup.center M)} (ha : kpTraceCutoff Λ a)
    {T : H →L[ℂ] H} (hT : ∀ x, T x = ∫ m, kpTraceSplitCut d α c ρ ψ a
      (D.restrictedTensor u) m • R m x ∂μ) (l : List L) {T' : H →L[ℂ] H}
    (hT' : ∀ x, T' x = ∫ m, kpTraceSplitCut d α c ρ ψ a
      (D.restrictedTensor (kpTraceInsertWordAt (fun t : L => ν t.1) (fun t => i t.1)
        (fun t => p t.1) (fun t => ⇑(kpTraceWordTest ν U hU F t)) l u)) m • R m x ∂μ) :
    kpDiscreteWordOperator (G := G) hδ ν j hc U hU F l ∘L T = T' := by
  ext1 x
  rw [hT']
  exact kpHeckeProduct.integral (W := L) (G := fun t => G t.1) (fun t => ν t.1)
    (fun t => U t.1) (fun t => hU t.1)
    (fun t => if t.2.2 then star (F t.1 t.2.1) else F t.1 t.2.1)
    D hOpen hπ hσ hδ hr hA (fun t => i t.1) (fun t => p t.1) (fun t => j t.1)
    (fun t => hj t.1) (fun t => he t.1) (fun t => hc t.1) hu hk hK α c μ ρ hψ ha hT l x

end Langlands.KazhdanPatterson
