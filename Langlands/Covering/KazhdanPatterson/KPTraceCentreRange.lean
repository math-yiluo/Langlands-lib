import Langlands.Covering.KazhdanPatterson.KPTraceQuotientCentre
import Langlands.Covering.KazhdanPatterson.KPTraceHaarImages

/-! # From local central power images to the quotient centre measure -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 450000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct NNReal
attribute [local instance] trivialCoefficientAction
open private RestrictedProductCocycleData.proper_projection from
  Langlands.Covering.KazhdanPatterson.KPTraceCoverTensor
open private closed_centre_set from Langlands.Covering.KazhdanPatterson.KPTraceCentrePowerProper

private theorem local_central_iff {G A : Type} [Group G] [CommGroup A] [Finite A]
    [TopologicalSpace G] [IsTopologicalGroup G] (σ : CentralTwoCocycle G A)
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center σ.Extension)] [BorelSpace (Subgroup.center σ.Extension)]
    (q : ℕ) (hq : IsProperMap (fun x : Subgroup.center G => x ^ q))
    (hπ : IsLocalHomeomorph (projection σ))
    (m : Measure (Subgroup.center G)) [m.IsHaarMeasure]
    (p : Measure (Subgroup.center σ.Extension)) [p.IsHaarMeasure]
    (h : kpTraceProjectedCentre σ q m p) (y : σ.Extension) :
    y ∈ Subgroup.center σ.Extension ↔ ∃ x : Subgroup.center G, x.val ^ q = y.right := by
  have hp := RestrictedProductCocycleData.proper_projection σ hπ
  have hpc : IsProperMap (kpTraceCentreProjection σ) :=
    isProperMap_of_comp_of_inj ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (hp.comp closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap)
      Subtype.val_injective
  have he := kpTrace_range_of_map (μ := m) (ν := p) hq hpc (Eq.symm h)
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := he.symm.subset (Set.mem_range_self (f := kpTraceCentreProjection σ) ⟨y,hy⟩)
    exact ⟨x,congrArg Subtype.val hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := he.subset (Set.mem_range_self (f := fun x : Subgroup.center G => x ^ q) x)
    have he' : projection σ z.val = projection σ y := (congrArg Subtype.val hz).trans hx
    have hzy : z.val⁻¹ * y ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center (by
      rw [MonoidHom.mem_ker,map_mul,map_inv,he',inv_mul_cancel])
    simpa only [mul_inv_cancel_left] using (Subgroup.center σ.Extension).mul_mem z.property hzy

private theorem adelic_central_iff {ι : Type} [Nonempty ι] {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] {J : ∀ i, Subgroup (G i)} {A H : Type} [CommGroup A]
    [Group H] [TopologicalSpace H] (D : RestrictedProductCocycleData J A)
    (Q : (Πʳ i, [G i, J i]) ≃ₜ* H) (q : ℕ)
    (h : ∀ i (y : (D.localCocycle i).Extension), y ∈ Subgroup.center (D.localCocycle i).Extension ↔
      ∃ x : Subgroup.center (G i), x.val ^ q = y.right)
    (ht : ∀ᶠ i in cofinite, ∀ x : Subgroup.center (G i), x.val ^ q ∈ J i ↔ x.val ∈ J i)
    (y : D.cocycle.Extension) :
    y ∈ Subgroup.center D.cocycle.Extension ↔ ∃ x : Subgroup.center H, x.val ^ q = Q y.right := by
  obtain ⟨u,rfl⟩ := D.coverMap_surjective y
  rw [D.coverMap_mem_center_iff]
  constructor
  · intro hu
    choose z hz using fun i => (h i (u i)).mp (hu i)
    have hm : ∀ᶠ i in cofinite, (z i).val ∈ J i := by
      filter_upwards [ht,(D.coverMap u).right.eventually] with i hi hi'
      rw [← hi (z i),hz]
      exact hi'
    let x : Πʳ i, [G i, J i] := ⟨fun i => (z i).val,hm⟩
    refine ⟨⟨Q x,(kpTraceCentreCoordinates.linear_centre Q x).mpr fun i => (z i).property⟩,?_⟩
    change Q x ^ q = Q (D.coverMap u).right
    rw [← map_pow]
    apply congrArg Q
    apply RestrictedProduct.ext
    exact hz
  · rintro ⟨x,hx⟩ i
    have hc := (kpTraceCentreCoordinates.linear_centre Q (Q.symm x.val)).mp
      (by rw [Q.apply_symm_apply]; exact x.property)
    refine (h i (u i)).mpr ⟨⟨Q.symm x.val i,hc i⟩,?_⟩
    have he : Q.symm x.val ^ q = (D.coverMap u).right := by
      rw [← map_pow,hx,Q.symm_apply_apply]
    exact congrArg (fun t : Πʳ j, [G j, J j] => t i) he

private theorem quotient_image {G E H M P : Type} [Group G] [Group E] [Group H] [Group M]
    [CommGroup P] [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace H]
    [TopologicalSpace M] [TopologicalSpace P] (e : G ≃ₜ* P × H) (d : E ≃ₜ* P × M)
    (π : E →* G) (hs : Function.Surjective π)
    (f : Subgroup.center M →* Subgroup.center H)
    (hf : ∀ y : Subgroup.center E, (f (kpTraceCentreSnd d y)).val = (e (π y.val)).2)
    (q : ℕ) (h : ∀ y, y ∈ Subgroup.center E ↔ ∃ x : Subgroup.center G, x.val ^ q = π y) :
    Set.range (fun x : Subgroup.center H => x ^ q) = Set.range f := by
  have he (x : Subgroup.center H) : kpTraceCentreSnd e (kpTraceSplitCentreEquiv e (1,x)) = x :=
    congrArg Prod.snd ((kpTraceSplitCentreEquiv e).symm_apply_apply (1,x))
  have hd (y : Subgroup.center M) : kpTraceCentreSnd d (kpTraceSplitCentreEquiv d (1,y)) = y :=
    congrArg Prod.snd ((kpTraceSplitCentreEquiv d).symm_apply_apply (1,y))
  have eqn (x : Subgroup.center G) (y : Subgroup.center E) (hxy : x.val ^ q = π y.val) :
      f (kpTraceCentreSnd d y) = kpTraceCentreSnd e x ^ q := by
    apply Subtype.ext
    rw [hf,← hxy,map_pow]
    rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    let z := kpTraceSplitCentreEquiv e (1,x)
    obtain ⟨y,hy⟩ := hs (z.val ^ q)
    let u : Subgroup.center E := ⟨y,(h y).mpr ⟨z,hy.symm⟩⟩
    exact ⟨kpTraceCentreSnd d u,(eqn z u hy.symm).trans (congrArg (· ^ q) (he x))⟩
  · rintro _ ⟨y,rfl⟩
    let u := kpTraceSplitCentreEquiv d (1,y)
    obtain ⟨z,hz⟩ := (h u.val).mp u.property
    exact ⟨kpTraceCentreSnd e z,(eqn z u hz).symm.trans (congrArg f (hd y))⟩

private theorem haar_of_image {H M : Type} [Group H] [Group M] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [MeasurableSpace (Subgroup.center H)] [BorelSpace (Subgroup.center H)]
    [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
    (f : Subgroup.center M →* Subgroup.center H) (hf : IsProperMap f) (q : ℕ) (hq : 0 < q)
    (hp : IsProperMap (fun x : Subgroup.center H => x ^ q))
    (h : Set.range (fun x : Subgroup.center H => x ^ q) = Set.range f)
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure] :
    ∃ ρ : Measure (Subgroup.center M), ρ.IsHaarMeasure ∧
      ρ.map f = (q : ℝ≥0)⁻¹ • ν.map (fun x => x ^ q) := by
  let : CommGroup (Subgroup.center H) :=
    { (inferInstance : Group (Subgroup.center H)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  have : LocallyCompactSpace (Subgroup.center H) := (closed_centre_set (G := H)).locallyCompactSpace
  have : LocallyCompactSpace (Subgroup.center M) := (closed_centre_set (G := M)).locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center H) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨ρ,hρ,he⟩ := (kpTraceHaarImages (powMonoidHom q) f hp hf ν).mp h
  refine ⟨(q : ℝ≥0)⁻¹ • ρ,IsHaarMeasure.nnreal_smul _ (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')),?_⟩
  rw [Measure.map_smul _ hf.continuous.measurable.aemeasurable,he]
  rfl

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
set_option maxRecDepth 8192
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "q₀" => n / kpCenterDegree (r+1) n c
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "X" => Subgroup.center H
local notation "Y" => Subgroup.center M

/-- The projected identities of the local Haar measures suffice to choose a
compatible Haar measure on the covering quotient centre. -/
def QuotientCentreMeasureStatement [IsTotallyComplex K] : Prop :=
  ∀ [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    [∀ w, (m w).IsHaarMeasure] (ν : Measure X) [ν.IsHaarMeasure],
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace Y] [∀ w : V, BorelSpace (Subgroup.center (B w))]
      [∀ w, (p w).IsHaarMeasure], C.ProjectedMeasures m p →
    ∃ ρ : Measure Y, ρ.IsHaarMeasure ∧ C.ProjectedQuotientCentres ν ρ

theorem quotientCentreMeasure [IsTotallyComplex K] : C.QuotientCentreMeasureStatement := by
  intro _ _ _ _ _ _ m p _ ν _
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ hmp
  obtain ⟨hl,hl',hl'',hb,hb',hb'',hg,hg',hg'',hh,he,he',he'',hq,hq',hq''⟩ :=
    C.tensorTopology (Nat.succ_ne_zero r)
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have hj : 0 < (q₀) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have heq := Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)
    rw [hz,mul_zero] at heq
    exact NeZero.ne n heq.symm
  have hfull := adelic_central_iff D Q (q₀)
    (fun w => local_central_iff _ _ (kpTrace_local_centre_pow_proper w r _ hj)
      (C.proj w) (m w) (p w) (hmp.1 w)) (hmp.2.mono fun _ hi => hi.2.2)
  have him := quotient_image e d (π₀) (kpNumberFieldAdelicProjection_surjective D)
    C.quotientCentreProjection (fun y => (congrArg Prod.snd (C.split_projection_apply y.val)).symm)
    (q₀) hfull
  exact haar_of_image C.quotientCentreProjection C.proper_quotientCentreProjection _ hj
    (proper_normOneCentre_pow (K := K) r _ hj) him ν

end KPTraceCoverData
end Langlands.KazhdanPatterson
