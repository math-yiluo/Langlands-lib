import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordStatement
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionProof

/-! # Local insertion in the full covering kernel -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.Archimedean Langlands.UnitaryOccurrence KPArchRadial KPTraceCoverData
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical Manifold ContDiff
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open private cover_factors from Langlands.Covering.KazhdanPatterson.KPJointTensorPullback
open private factor_coord from Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates

section Word
variable {W : Type} {X : W → Type} [∀ w, MeasurableSpace (X w)]
  (m : ∀ w, Measure (X w)) {E : Type} [Group E] (j : ∀ w, X w → E) (d : ∀ w, X w → ℂ)

private theorem wordOnCoset (Y : Subgroup E) (hj : ∀ w x, j w x ∈ Y)
    (g : E) (hg : ∀ z ∈ Y, Commute g z) (c : ℂ) (k f : E → ℂ)
    (he : ∀ y ∈ Y, k (g * y) = c * f y) (l : List W) :
    ∀ y ∈ Y, kpTraceInsertWord m j d l k (g * y) = c * kpTraceInsertWord m j d l f y := by
  induction l with
  | nil => exact he
  | cons w l ih =>
    intro y hy
    change kpTraceInsert (m w) (j w) (d w) (kpTraceInsertWord m j d l k) (g * y) =
      c * kpTraceInsert (m w) (j w) (d w) (kpTraceInsertWord m j d l f) y
    rw [kpTraceInsert, kpTraceInsert, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hx := Y.inv_mem (hj w x)
    rw [← mul_assoc, ← (hg _ hx).eq, mul_assoc, ih _ (Y.mul_mem hx hy), mul_left_comm]

private theorem wordIntegral [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure] [SigmaFinite μ]
    [∀ w, TopologicalSpace (X w)] [∀ w, BorelSpace (X w)] [∀ w, T2Space (X w)]
    [∀ w, SecondCountableTopology (X w)] [∀ w, SigmaFinite (m w)]
    [∀ w, IsFiniteMeasureOnCompacts (m w)]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R : E →* H →L[ℂ] H) (x : H) (hx : Continuous fun z => R z x)
    (hj : ∀ w, Continuous (j w)) (hd : ∀ w, Continuous (d w)) (hD : ∀ w, HasCompactSupport (d w))
    {k : E → ℂ} (hk : Continuous k) (hK : HasCompactSupport k)
    (P : W → H →L[ℂ] H) (hP : ∀ w y, P w y = ∫ t, d w t • R (j w t) y ∂m w) (l : List W) :
    (l.map P).prod (∫ z, k z • R z x ∂μ) = ∫ z, kpTraceInsertWord m j d l k z • R z x ∂μ := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have ht := kpTraceInsertWord.test m hj hd hD hk hK l
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hP]
    exact (kpTraceInsert.integral (m w) μ R x hx (hj w) (hd w) (hD w) ht.1 ht.2).symm
end Word

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Γ" => kpPureArchimedeanSubgroup D
local notation "Y" => kpFiniteAdelicCover D
local notation "Z" => (D).cocycle.Extension
local notation "B" => fun v : KTheory.NumberFieldPlace K => ((D).localCocycle v).Extension
local notation "Q" => fun v : FinitePlace K => (B) (.inl v)
local notation "extF" => finiteCoverExtension D C.ε.val

section Insert
variable {W : Type} {X : W → Type} [∀ w, MeasurableSpace (X w)]
    (m : ∀ w, Measure (X w)) (i : W → FinitePlace K)
    (a : ∀ w, X w → (C.datum.localCocycle (.inl (i w))).Extension) (d : ∀ w, X w → ℂ)
    (l : List W) (u : ∀ v, (C.datum.localCocycle (.inl v)).Extension → ℂ)

private theorem insertExtension :
    extF (kpTraceInsertWordAt («G» := Q) m i a d l u) =
      kpTraceInsertWordAt («G» := B) m (fun w => .inl (i w)) a d l (extF u) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change extF (kpTraceInsertAt («Y» := Q) (m w) (i w) (a w) (d w)
      (kpTraceInsertWordAt _ _ _ _ l u)) =
      kpTraceInsertAt («Y» := B) (m w) (.inl (i w)) (a w) (d w)
        (kpTraceInsertWordAt _ _ _ _ l (extF u))
    rw [← ih]
    funext v
    cases v with
    | inl v =>
      by_cases hv : v = i w
      · subst v
        simp only [finiteCoverExtension, kpTraceInsertAt, Function.update_self]
      · simp only [finiteCoverExtension, kpTraceInsertAt, Function.update_of_ne hv,
          Function.update_of_ne (show (Sum.inl v : KTheory.NumberFieldPlace K) ≠ .inl (i w) from
            fun h => hv (Sum.inl.inj h))]
    | inr v => simp [finiteCoverExtension, kpTraceInsertAt]

private theorem insertProduct (j : ∀ w, X w → Z) (hj : ∀ w x, j w x ∈ Y)
    (ha : ∀ w, j w = (D).localEmbedding (.inl (i w)) ∘ a w)
    (hu : (D).IsGenuineLocalFactors C.ε.val⁻¹ (extF u))
    (k : Z → ℂ) (b : Γ → ℂ)
    (he : ∀ (g : Γ) (y : Y), k (g.val * y.val) = b g * finiteCoverTensor D C.ε.val⁻¹ u y)
    (g : Γ) (y : Y) :
    kpTraceInsertWord m j d l k (g.val * y.val) =
      b g * finiteCoverTensor D C.ε.val⁻¹ (kpTraceInsertWordAt («G» := Q) m i a d l u) y := by
  have h' : (D).IsGenuineLocalFactors C.ε.val⁻¹ (extF (kpTraceInsertWordAt («G» := Q) m i a d l u)) := by
    rw [insertExtension]
    exact kpTraceInsertWordAt.genuine m (fun w => .inl (i w)) a d hu l
  have hp (z : Z) (hz : z ∈ Y) : k (g.val * z) = b g * (D).restrictedTensor (extF u) z :=
    (he g ⟨z,hz⟩).trans (congrArg (b g * ·) (finiteCoverExtension_eval D hu ⟨z,hz⟩).symm)
  refine (wordOnCoset m j d Y hj g.val (fun z hz =>
    kpCommute_archimedean_finite D _ _ g.property hz) (b g) k _ hp l y.val y.property).trans ?_
  apply congrArg (b g * ·)
  refine Eq.trans ?_ (finiteCoverExtension_eval D h' y)
  change _ = (D).restrictedTensor (extF (kpTraceInsertWordAt («G» := Q) m i a d l u)) y.val
  rw [insertExtension, kpTraceInsertWordAt.tensor m (fun w => .inl (i w)) a d hu l, funext ha]
end Insert

end KPTraceCoverData
open private finiteCovariance from Langlands.Covering.KazhdanPatterson.KPLabelConvolutionProof

/-- Apply a word in the outside Hecke algebras to the full covering integral. -/
theorem kpLabelConvolutionWord : KPLabelConvolutionWordStatement := by
  intro K _ _ n _ hζ C Γ Y Z V hv τ u hu t b k hk hK hg he W G S _ _ m _ U hU F j i L l k' t'
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology _ (S w)
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, T2Space (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion 2
    exact (S w).t2Space
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
    have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
    infer_instance
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  let : MeasurableSpace Z := borel _
  have : BorelSpace Z := ⟨rfl⟩
  have : LocallyCompactSpace Z := cov.locallyCompactSpace
  have : T2Space Z := cov.t2Space
  have : SecondCountableTopology Z := cov.secondCountableTopology
  have : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
  have hj (w : W) : ⇑(j w) = C.datum.localEmbedding (.inl w.val) ∘ i w := by
    funext y
    exact (factor_coord (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ) (C.datum.localEmbedding (.inl w.val))
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceAdelicEmbedding_apply hζ 0 C.hc C.ρ C.hJ C.s C.hs w.val) y).symm
  have ht (w : W) : Continuous (j w) := by
    rw [hj]
    exact (C.datum.continuous_localEmbedding C.levels _).comp (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  have hy (w : W) (z : G w) : j w z ∈ Y := by
    rw [← C.traceFiniteMap_inclusion w.val z]
    exact C.traceFiniteMap_mem _
  let μ := fun s : L => m s.1
  let J := fun s : L => ⇑(j s.1)
  let B := fun s : L => kpTraceWordTest (m := 1) m U hU F s
  let d := fun s : L => ⇑(B s)
  have hJ : ∀ s, Continuous (J s) := fun s => ht s.1
  have hd : ∀ s, Continuous (d s) := fun s => (B s).continuous
  have hD : ∀ s, HasCompactSupport (d s) := fun s => (B s).hasCompactSupport
  have htest := kpTraceInsertWord.test (X := fun s : L => G s.1) μ hJ hd hD hk hK l
  refine ⟨htest.1, htest.2, ?_, ?_, ?_⟩
  · intro a
    exact kpTraceInsertWord.covariant (X := fun s : L => G s.1) μ J d l _
      (C.datum.cocycle.inl_mem_center a) _ (hg a)
  · exact insertProduct C (X := fun s : L => G s.1) μ (fun s => s.1.val) (fun s => i s.1) d l t
      J (fun s => hy s.1) (fun s => hj s.1) (cover_factors C V u hv (finiteCovariance C V u hu))
      k b he
  · intro ν hν hfin hc I x
    let R := kpL2BoundedAction hν
    have hx : Continuous fun z => R z x :=
      continuous_kpL2RightAction_orbit hν (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
        hζ 0 C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor) C.levels C.proj (by decide : (2:ℕ) ≠ 0)
        (fun a => Subtype.ext a.property) x
    let P := fun s : L => kpLocalHeckeOperator hν (m s.1) (j s.1) (hc s.1) (B s)
    exact wordIntegral (X := fun s : L => G s.1) μ J d (coverHaarMeasure cov) R x hx hJ hd hD
      hk hK P (fun _ _ => rfl) l

end Langlands.KazhdanPatterson
