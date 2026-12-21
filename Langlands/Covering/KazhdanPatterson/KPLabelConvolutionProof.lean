import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionStatement
import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionProof
import Langlands.Covering.KazhdanPatterson.KPJointCoverSelected

/-! # Descent and integration of the linear labelled covering test -/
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

open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
open private coefficient_eq from Langlands.Covering.KazhdanPatterson.KPJointFiniteTest
open private transport_fixed transport_finite transport_arch from
  Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionProof

private theorem compactPullback {U Y S : Type} [Group U] [TopologicalSpace U] [CompactSpace U]
    [Group Y] [TopologicalSpace Y] [T2Space Y] [Fintype S] {G : S → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] (q : kpJointOpenProduct U (∀ i, G i) Y)
    (k : Y → ℂ) (u : ∀ i, SchwartzBruhat (G i))
    (h : kpJointTensorPullback q.hom k (fun i => u i)) :
    Continuous k ∧ HasCompactSupport k := by
  constructor
  · have hr : ContinuousOn k (q.hom.range : Set Y) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply (q.assembly.proper.isClosedMap.isQuotientMap q.assembly.proper.continuous
        q.assembly.onto).continuous_iff.mpr
      have he : (q.hom.range : Set Y).domRestrict k ∘ q.assembly.hom =
          fun p => ∏ i, u i (p.2 i) := funext fun p => h.2 p.1 p.2
      rw [he]
      exact continuous_finsetProd _ fun i _ => (u i).continuous.comp
        ((continuous_apply i).comp continuous_snd)
    have hc : IsClosed (q.hom.range : Set Y) := q.proper.isClosedMap.isClosed_range
    have hz : ContinuousOn k (q.hom.range : Set Y)ᶜ :=
      continuousOn_const.congr fun y hy => by exact of_not_not (fun hn => hy (h.1 y hn))
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ q.hom.range
    · exact hr.continuousAt (q.isOpen.mem_nhds hy)
    · exact hz.continuousAt (hc.isOpen_compl.mem_nhds hy)
  · have hp := isCompact_univ_pi (s := fun i => tsupport (u i))
      (fun i => (u i).hasCompactSupport.isCompact)
    apply HasCompactSupport.intro (((isCompact_univ (X := U)).prod hp).image q.proper.continuous)
    intro y hy
    by_contra hn
    obtain ⟨⟨a,g⟩, rfl⟩ := h.1 y hn
    rw [h.2] at hn
    exact hy ⟨(a,g), ⟨Set.mem_univ _, fun i _ => subset_tsupport (u i)
      (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))⟩, rfl⟩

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
local notation "p" => kpNumberFieldAdelicProjection D
local notation "j" => kpPureArchimedeanInl D
local notation "q" => coverAssembly D C.levels C.proj

private theorem descendLabel (b : Γ → ℂ) (hb : ∀ a x, b (j a * x) = (C.ε.val a : ℂ)⁻¹ * b x)
    (t : ∀ v : FinitePlace K, ((D).localCocycle (.inl v)).Extension → ℂ) :
    ∃ k : Z → ℂ, (∀ a x, k (inl (D).cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) ∧
      (q).Factors k b (finiteCoverTensor D C.ε.val⁻¹ t) := by
  let f := finiteCoverTensor D C.ε.val⁻¹ t
  have hf (a : rootsOfUnity n K) (y z : Y) (he : y.val = inl (D).cocycle a * z.val) :
      f y = (C.ε.val a : ℂ)⁻¹ * f z := by simp [f, finiteCoverTensor, he, mul_assoc, mul_left_comm]
  have he (g g' : Γ) (y y' : Y) (h : g.val * y.val = g'.val * y'.val) :
      b g * f y = b g' * f y' := by
    have hp : p g.val = p g'.val := by
      have hh : coverProduct D (g,y) = coverProduct D (g',y') := h
      have hz := congrArg Prod.fst ((coverProduct_split D g y).symm.trans
        ((congrArg (fun x => AdelicGL.split K 2 (p x)) hh).trans (coverProduct_split D g' y')))
      rw [← ofInfinite_kpPureArchimedeanProjection D g, ← ofInfinite_kpPureArchimedeanProjection D g']
      exact congrArg (AdelicGL.ofInfinite K 2) hz
    let a := (g.val * g'.val⁻¹).left
    have ha : g.val * g'.val⁻¹ = inl (D).cocycle a :=
      (kpNumberFieldAdelicProjection_eq_one_iff D _).mp (by rw [map_mul, map_inv, hp, mul_inv_cancel])
    have hg : g = j a * g' := Subtype.ext (mul_inv_eq_iff_eq_mul.mp ha)
    have hy : y'.val = inl (D).cocycle a * y.val := by
      apply mul_left_cancel (a := g'.val)
      rw [← h, ← mul_assoc, Subgroup.mem_center_iff.mp ((D).cocycle.inl_mem_center a) g'.val,
        ← mul_inv_eq_iff_eq_mul.mp ha]
    rw [hg, hb, hf a y' y hy, mul_assoc, mul_left_comm]
  choose s hs using (q).onto
  let k := fun x : Z => b (s x).1 * f (s x).2
  have hk (g : Γ) (y : Y) : k (g.val * y.val) = b g * f y := he _ _ _ _ (hs _)
  refine ⟨k, ?_, hk⟩
  intro a x
  obtain ⟨⟨g,y⟩,rfl⟩ := (q).onto x
  rw [coverAssembly_apply, ← mul_assoc, hk, show inl (D).cocycle a * g.val = (j a * g).val from rfl,
    hk, hb, mul_assoc]

variable (V : Finset (FinitePlace K))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "U" => kpJointTail (D).liftedLevel V
local notation "O" => kpOutsideLevel (D).liftedLevel (Set.range (selected V))
local notation "P" => kpJointCoordinates (D).liftedLevel V (fun v => C.traceLocalEquiv v.val)

private theorem finiteCovariance (u : ∀ v, (G) v → ℂ)
    (hu : ∀ v a x, u v (inl ((τ) v) a * x) = (((ε) v).val a : ℂ)⁻¹ * u v x) :
    let t := kpJointFiniteCover C V u
    ∀ v a x, t v (inl ((D).localCocycle (.inl v)) a * x) = (C.ε.val⁻¹ a : ℂ) * t v x := by
  intro t v a x
  by_cases h : v ∈ V
  · let e := WeilHilbertSymbol.kpTraceTwistedEquiv hζ 0 C.hc C.ρ C.hJ C.s C.hs v
    have he : e (inl ((D).localCocycle (.inl v)) a) =
        inl (kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ) (kpFinitePlaceCoefficientEquiv hζ v a) :=
      map_inl C v a
    dsimp only [t, kpJointFiniteCover]
    rw [dite_eq_left h, Function.comp_apply, map_mul, he, hu, coefficient_eq C v, MonoidHom.inv_apply,
      Function.comp_apply]
    simp
  · dsimp only [t, kpJointFiniteCover]
    rw [dite_eq_right h]
    exact kpTraceTailUnit_genuine _ _ _ _ _

private theorem tail_mem (a : U) : P (a,1) ∈ O := by
  have hi (v : V) : P (a,1) (.inl v.val) = 1 := by
    rw [kpJointCoordinates.inside _ _ _ _ v]
    exact map_one _
  constructor
  · rintro (v|v)
    · by_cases h : v ∈ V
      · rw [hi ⟨v,h⟩]
        exact Subgroup.one_mem _
      · rw [kpJointCoordinates.outside _ _ _ _ ⟨v,h⟩]
        exact (a ⟨v,h⟩).property
    · exact Subgroup.one_mem _
  · rintro _ ⟨v,rfl⟩
    exact hi v

private theorem tail_range (y : (D).RestrictedLocalCovers) (hy : y ∈ O) :
    ∃ a : U, C.traceFiniteMap (P (a,1)) = C.traceFiniteMap y := by
  let a : U := fun w => ⟨y (.inl w.val), hy.1 _⟩
  refine ⟨a, congrArg (D).coverMap ?_⟩
  apply RestrictedProduct.ext
  rintro (v|v)
  · rw [(D).restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces]),
        (D).restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])]
    by_cases h : v ∈ V
    · rw [kpJointCoordinates.inside _ _ _ _ ⟨v,h⟩, hy.2 (.inl v) ⟨⟨v,h⟩,rfl⟩]
      exact map_one _
    · rw [kpJointCoordinates.outside _ _ _ _ ⟨v,h⟩]
  · rw [(D).restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v)),
      (D).restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))]

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpL2BoundedAction hν
local notation "ρ" => (R).comp C.traceFiniteMap
local notation "ι" => fun v : V => C.traceFiniteInclusion v.val
local notation "A" => C.jointCoverTailAction hν V

omit hfin in
private theorem tail_projection : (fixedSpace ρ O).starProjection = fixedProjection A := by
  have he : fixedSpace ρ O = fixedSubspace A := by
    ext x
    constructor
    · intro hx a
      exact mem_fixedSpace.mp hx _ (C.tail_mem V a)
    · intro hx
      apply mem_fixedSpace.mpr
      intro y hy
      obtain ⟨a, ha⟩ := C.tail_range V y hy
      change R (C.traceFiniteMap y) x = x
      rw [← ha]
      exact hx a
  unfold fixedProjection
  exact (show ∀ (X X₂ : Submodule ℂ H) [X.HasOrthogonalProjection] [X₂.HasOrthogonalProjection],
    X = X₂ → X.starProjection = X₂.starProjection from by
      rintro X X₂ _ _ rfl
      rfl) _ _ he

local notation "jv" => fun v : V => C.traceFiniteMap.comp (C.traceFiniteInclusion v.val)
local notation "hn₀" => fun g x => (kpL2RightTranslate ν hν g).norm_map x

private theorem linear_projection
    [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure Γ) [β.IsHaarMeasure]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Γ]
    (b : ManifoldTestFunction 𝓘(ℝ, E) Γ) [∀ v, TopologicalSpace ((G) v)]
    [∀ v, IsTopologicalGroup ((G) v)] [∀ v, SecondCountableTopology ((G) v)]
    [∀ v, MeasurableSpace ((G) v)] [∀ v, BorelSpace ((G) v)]
    (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure]
    (hc₀ : ∀ v x, Continuous fun g => R ((jv) v g) x) (u : ∀ v, SchwartzBruhat ((G) v))
    (B : Set (Submodule ℂ H)) (d : Submodule ℂ H → ℝ) (a : ℝ) :
    let M := kpLabelSpace hν C.ε.val B d a
    let R₁ := kpLabelAction hν C.ε.val B d a
    let π := R₁.comp C.traceFiniteMap
    let σ := R₁.comp (Γ).subtype
    ∀ (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun g => π ((ι) v g) x)
      (hσ : IsContinuousRepresentation σ),
    let L := integratedManifoldTestAction 𝓘(ℝ, E) σ hσ β b
    let T := kpFiniteTests π ι m hn hc u (Finset.univ : Finset V).toList ∘L
      (L ∘L (fixedSpace π O).starProjection)
    let F := kpFiniteTestProduct m R jv hn₀ hc₀ u
    let J := C.genuineArchKernel hν β b.val
      (b.contMDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
    ∀ x, kpLabelExtension hν C.ε.val B d a T x = F (fixedProjection A (J (M.starProjection x))) := by
  intro M R₁ π σ hn hc hσ L T F J x
  have hJ (g) (z : M) : M.subtypeL (π g z) = ρ g (M.subtypeL z) := rfl
  have hp := transport_fixed π ρ M.subtypeL hJ O
    (fun g => kpLabelAction_inner hν C.ε.val B d a (C.traceFiniteMap g))
    (fun g z w => (kpL2RightTranslate ν hν (C.traceFiniteMap g)).inner_map_map z w)
  have hf := transport_finite π ρ M.subtypeL hJ ι m hn hc
    (fun g x => (kpL2RightTranslate ν hν (C.traceFiniteMap g)).norm_map x) hc₀ u
    (Finset.univ : Finset V).toList
  have ha (z : M) : M.subtypeL (L z) = J (M.subtypeL z) :=
    transport_arch σ (C.pureArchAction hν) M.subtypeL (fun _ _ => rfl) hσ β b z
  have hcomm : Commute J (fixedProjection A) := kpJointTailSpace.commute A
    (fun g z => (kpL2RightTranslate ν hν (C.jointCoverMap V (g,1)).val).norm_map z) J
    (fun g => C.genuineArchKernel_finite hν β b.val _ (C.jointCoverMap V (g,1)))
  change M.subtypeL (kpFiniteTests π ι m hn hc u (Finset.univ : Finset V).toList
    (L ((fixedSpace π O).starProjection (M.orthogonalProjectionOnto x)))) = _
  rw [hf, ha, hp, C.tail_projection V hν]
  exact congrArg F (DFunLike.congr_fun hcomm.eq (M.starProjection x))

private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : SecondCountableTopology U := by
  have := finitePlace_countable K
  have hsc := (C.tensorTopology (by decide)).2.2.2.2.1
  have : ∀ w : W, SecondCountableTopology ((D).liftedLevel (.inl w.val)) := fun w => by
    let := hsc (.inl w.val)
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance
private local instance : T2Space Y := by
  have := finiteAdelicGL_t2Space K 2
  exact (finiteProjection_cover D C.levels C.proj).t2Space
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
private local instance : SecondCountableTopology Y := by
  have := (C.tensorTopology (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((τ) v) (S v)
local notation "lc" => fun v : V => (S v).locallyCompactSpace
local notation "Q" => C.jointCoverCoordinates V S hV hv
local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

include hfin in
private theorem finite_integral (x : H) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    haveI : ∀ v, IsTopologicalGroup ((G) v) := tg
    haveI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ (hc₀ : ∀ v x, Continuous fun g => R ((jv) v g) x) (u : ∀ v, SchwartzBruhat ((G) v))
      (f : Y → ℂ), Continuous f → kpJointTensorPullback (C.jointCoverMap V) f (fun v => u v) →
    kpFiniteTestProduct m R jv hn₀ hc₀ u (fixedProjection A x) =
      (C.jointCoverMass V hv hV S η m : ℂ) • ∫ y : Y, f y • R y.val x ∂η := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, LocallyCompactSpace ((G) v) := lc
  have := C.compact_jointCoverTail V hv
  intro hc₀ u f hf hp
  exact (Q).test_product («A» := Z) (E := H) (B := G)
    (kpJointTailLaw U) η m (Y).subtype R hn₀
    (fun z => (continuous_kpL2RightAction_orbit hν hLift C.levels C.proj (by decide : (2:ℕ) ≠ 0)
      (fun a => Subtype.ext a.property) z).comp continuous_subtype_val) jv hc₀
    (fun v z => (C.jointCoverMap_single V v z).trans (C.traceFiniteMap_inclusion v.val z).symm)
    f hf hp.1 u hp.2 x

local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
private local instance : SecondCountableTopology Γ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace Γ :=
  (isFiniteCentralCover_kpPureArchimedeanProjection D C.levels C.proj).locallyCompactSpace

private theorem full_integral [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure Γ) [β.IsHaarMeasure]
    (b : Γ → ℂ) (hb : Integrable b β) (f : Y → ℂ) (hf : Integrable f η)
    (k : Z → ℂ) (hk : Continuous k) (he : (q).Factors k b f) (x : H) :
    (∫ y : Y, f y • R y.val (C.genuineArchKernel hν β b hb x) ∂η) =
      ((q).scale β η (coverHaarMeasure cov) : ℂ) •
        kpTraceCoverIntegral D C.levels C.proj C.rationalLift hν k x := by
  have hp := (q).product_integral β η (coverHaarMeasure cov) R hn₀
    (continuous_kpL2RightAction_orbit hν hLift C.levels C.proj (by decide : (2:ℕ) ≠ 0)
      (fun a => Subtype.ext a.property)) b hb f hf k hk he x
  simp only [coverAssembly_finite, coverAssembly_arch] at hp
  exact hp

end KPTraceCoverData

/-- The Haar factor and the global kernel both precede the label restriction. -/
theorem kpLabelConvolution : KPLabelConvolutionStatement := by
  intro K _ _ n _ hζ C Γ Y Z cov _ _ β _ _ _ η _ V hV hv τ G S _ _ m _ c
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : ∀ v, TopologicalSpace (G v) := fun v => (S v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (S v).isTopologicalGroup
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology _ (S v)
  have := C.compact_jointCoverTail V hv
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
    have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
    infer_instance
  let : MeasurableSpace Z := borel _
  have : BorelSpace Z := ⟨rfl⟩
  have : LocallyCompactSpace Z := cov.locallyCompactSpace
  have : T2Space Z := cov.t2Space
  have : SecondCountableTopology Z := cov.secondCountableTopology
  have : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
  have : SecondCountableTopology Y := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space Y := Topology.IsEmbedding.subtypeVal.t2Space
  have : LocallyCompactSpace Y :=
    (finiteProjection_cover C.datum C.levels C.proj).locallyCompactSpace
  refine ⟨mul_pos (C.jointCoverMass_pos V hv hV S η m)
    ((coverAssembly C.datum C.levels C.proj).scale_pos β η (coverHaarMeasure cov)), ?_⟩
  intro E _ _ _ b hb u hu t
  let f := finiteCoverTensor C.datum C.ε.val⁻¹ t
  have hp := kpJointTensorPullback.cover C V (fun v => u v) hV hv (C.finiteCovariance V _ hu)
  obtain ⟨hf, hf'⟩ := compactPullback (C.jointCoverCoordinates V S hV hv) f u hp
  obtain ⟨k, ha, he⟩ := C.descendLabel b.val hb t
  obtain ⟨hk, hk'⟩ := he.test b.contMDiff.continuous b.hasCompactSupport hf hf'
  refine ⟨k, hk, hk', ha, he, ?_⟩
  intro ν hν hfin B d a M R π σ ι U hn hc hσ L T x
  have hc₀ (v : V) (z : Lp ℂ 2 ν) : Continuous fun g =>
      kpL2BoundedAction hν ((C.traceFiniteMap.comp (ι v)) g) z := by
    simp only [MonoidHom.comp_apply, ι, C.traceFiniteMap_inclusion]
    exact C.continuous_twisted_orbit v.val (S v) ν hν hfin z
  have hi := b.contMDiff.continuous.integrable_of_hasCompactSupport (μ := β) b.hasCompactSupport
  refine (C.linear_projection V hν β b m hc₀ u B d a hn hc hσ x).trans ?_
  refine (C.finite_integral V hν hv hV S η m
    (C.genuineArchKernel hν β b.val hi (M.starProjection x)) hc₀ u f hf hp).trans ?_
  rw [C.full_integral hν η β b.val hi f (hf.integrable_of_hasCompactSupport hf') k hk he,
    smul_smul, show c = _ * _ from rfl, Complex.ofReal_mul]

end Langlands.KazhdanPatterson
