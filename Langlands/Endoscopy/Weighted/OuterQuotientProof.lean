import Langlands.Endoscopy.Weighted.OuterQuotient
import Langlands.Analysis.Local.QuotientMass
import Langlands.Analysis.Local.QuotientOrbitalInStages

/-! # Proof of the finite outer sum for integrals on centralizer quotients

The first part works in `Langlands.QuotientIntegration`. A compact subset of `H \ G` is covered by
the pairwise disjoint images of finitely many cosets `g K` of a compact open subgroup, with
representatives over the compact set. For `Z ≤ H` and a right `K`-invariant function on `Z \ G`
supported over these images, integration in stages reduces integrability and the integral to the
finitely many fibers over the `H g`, weighted by the masses of the images.

The second part proves `OuterQuotientStatement` by transporting the inner quotient `A \ D` to
`(Z ∩ H) \ H` along the identification `D ≃ H` of `OuterMeasures`. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.QuotientIntegration

universe u v

section Cosets

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact subset of `H \ G` is covered by the images of finitely many cosets `g K` with
pairwise disjoint images, where every `H g` lies in the compact set. -/
theorem exists_finset_cosetImage_cover (H : Subgroup G) (K : OpenSubgroup G)
    {S : Set (LeftQuotient H)} (hS : IsCompact S) :
    ∃ T : Finset G, (∀ g ∈ T, leftQuotientMap H g ∈ S) ∧
      (T : Set G).PairwiseDisjoint (cosetImage H K.toSubgroup) ∧
      ∀ p ∈ S, ∃ g ∈ T, p ∈ cosetImage H K.toSubgroup g := by
  classical
  have hself (p : LeftQuotient H) : p ∈ cosetImage H K.toSubgroup p.out := by
    have h := mem_cosetImage_self H K.toSubgroup p.out
    rw [Quotient.out_eq] at h
    exact h
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover
    (fun p => cosetImage H K.toSubgroup p.out)
    (fun p _ => (isOpen_cosetImage H K.isOpen p.out).mem_nhds (hself p))
  let T₀ : Finset G := t.image Quotient.out
  have hT₀ (p : LeftQuotient H) (hp : p ∈ t) : p.out ∈ T₀ := Finset.mem_image_of_mem _ hp
  obtain ⟨T, hTR, hTd, hTc⟩ := exists_finset_pairwiseDisjoint_cosetImage H (K := K.toSubgroup)
    K.isOpen T₀.finite_toSet.isCompact (fun _ => True) (R := {g | leftQuotientMap H g ∈ S})
    (by
      intro g hg _
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hg
      refine ⟨p.out, ?_, mem_cosetImage_self H K.toSubgroup p.out⟩
      show leftQuotientMap H p.out ∈ S
      rw [leftQuotientMap_apply, Quotient.out_eq]
      exact htS p hp)
  refine ⟨T, fun g hg => hTR hg, hTd, fun p hp => ?_⟩
  obtain ⟨p₀, hp₀t, hpp₀⟩ := Set.mem_iUnion₂.1 (hcover hp)
  obtain ⟨x, hxT, hx⟩ := hTc p₀.out (hT₀ p₀ hp₀t) trivial
  have hxp : cosetImage H K.toSubgroup x = cosetImage H K.toSubgroup p₀.out := by
    rcases cosetImage_eq_or_disjoint H K.toSubgroup x p₀.out with h | h
    · exact h
    · exact absurd (mem_cosetImage_self H K.toSubgroup p₀.out) (Set.disjoint_left.1 h hx)
  exact ⟨x, hxT, hxp ▸ hpp₀⟩

variable {Z H : Subgroup G}

/-- Over the image of `g K`, the fiber of a right `K`-invariant function over `H g'` is a right
translate of its fiber over `H g`. -/
theorem exists_relativeLeftQuotientMap_eq_of_mem_cosetImage {E : Type v} (K : OpenSubgroup G)
    (f : LeftQuotient Z → E) (hf : ∀ (k : K) q, f (rightTranslate Z k.val q) = f q)
    {g g' : G} (hg : leftQuotientMap H g' ∈ cosetImage H K.toSubgroup g) :
    ∃ h : H, ∀ q, f (relativeLeftQuotientMap Z H g' q) =
      f (relativeLeftQuotientMap Z H g (rightTranslate (Z.subgroupOf H) h q)) := by
  obtain ⟨h, hh⟩ := (mem_cosetImage_iff K.toSubgroup g g').1 hg
  refine ⟨h⁻¹, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h l =>
    have he : l.val * g' = (l * h⁻¹ : H).val * g * (g⁻¹ * (h.val * g')) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    change f (leftQuotientMap Z (l.val * g')) = f (leftQuotientMap Z ((l * h⁻¹ : H).val * g))
    rw [he]
    exact hf ⟨_, hh⟩ (leftQuotientMap Z ((l * h⁻¹ : H).val * g))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Off the support, every fiber vanishes. -/
theorem relativeLeftQuotientMap_eq_zero_of_not_mem {E : Type v} [Zero E] (hZH : Z ≤ H)
    (f : LeftQuotient Z → E) {U : Set (LeftQuotient H)}
    (hf : Function.support f ⊆ leftQuotientProjection hZH ⁻¹' U)
    {g : G} (hg : leftQuotientMap H g ∉ U) (q : LeftQuotient (Z.subgroupOf H)) :
    f (relativeLeftQuotientMap Z H g q) = 0 := by
  induction q using Quotient.inductionOn with
  | h h =>
    change f (leftQuotientMap Z (h.val * g)) = 0
    by_contra hn
    have hm := hf (show leftQuotientMap Z (h.val * g) ∈ Function.support f from hn)
    exact hg (by simpa only [Set.mem_preimage, leftQuotientProjection_mk,
      leftQuotientMap_subgroup_mul] using hm)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Evaluation of a finite sum of constants on pairwise disjoint coset images. -/
theorem sum_indicator_cosetImage_apply {β : Type v} [AddCommMonoid β] (K : Subgroup G)
    {T : Finset G} (hT : (T : Set G).PairwiseDisjoint (cosetImage H K)) (c : G → β)
    {g' : G} {b : β} (hin : ∀ g ∈ T, leftQuotientMap H g' ∈ cosetImage H K g → c g = b)
    (hout : (∀ g ∈ T, leftQuotientMap H g' ∉ cosetImage H K g) → b = 0) :
    ∑ g ∈ T, (cosetImage H K g).indicator (fun _ => c g) (leftQuotientMap H g') = b := by
  classical
  by_cases h : ∃ g ∈ T, leftQuotientMap H g' ∈ cosetImage H K g
  · obtain ⟨g₀, hg₀T, hg₀⟩ := h
    rw [Finset.sum_eq_single g₀, Set.indicator_of_mem hg₀, hin g₀ hg₀T hg₀]
    · intro g hgT hne
      exact Set.indicator_of_notMem
        (fun hg => Set.disjoint_left.1 (hT hgT hg₀T hne) hg hg₀) _
    · intro hn
      exact absurd hg₀T hn
  · simp only [not_exists, not_and] at h
    rw [hout h]
    exact Finset.sum_eq_zero fun g hg => Set.indicator_of_notMem (h g hg) _

end Cosets

section InStages

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z H : Subgroup G}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
  [SFinite μH] {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
  [μZ.IsOpenPosMeasure] {μZH : Measure (Z.subgroupOf H)} [μZH.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts μZH] {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
  [SFinite νH] {νZH : Measure (LeftQuotient (Z.subgroupOf H))}
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integration in stages over finitely many compact open cosets.** For a strongly measurable
function on `Z \ G`, right invariant under a compact open subgroup `K` and supported over the
pairwise disjoint images of finitely many cosets `g K` in `H \ G`, integrability is equivalent to
integrability of the fibers over the `H g`, and the integral is the sum of the fiber integrals
weighted by the masses of the images. -/
theorem integrable_and_integral_eq_sum_cosetImage_in_stages
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (T : Finset G)
    (hT : (T : Set G).PairwiseDisjoint (cosetImage H K.toSubgroup))
    (f : LeftQuotient Z → E) (hf : StronglyMeasurable f)
    (hsupp : Function.support f ⊆
      leftQuotientProjection hZH ⁻¹' ⋃ g ∈ T, cosetImage H K.toSubgroup g)
    (hinv : ∀ (k : K) q, f (rightTranslate Z k.val q) = f q) :
    (Integrable f νZ ↔
      ∀ g ∈ T, Integrable (fun q => f (relativeLeftQuotientMap Z H g q)) νZH) ∧
    (Integrable f νZ → ∫ q, f q ∂νZ = ∑ g ∈ T, νH.real (cosetImage H K.toSubgroup g) •
      ∫ q, f (relativeLeftQuotientMap Z H g q) ∂νZH) := by
  classical
  have hVm (g : G) : MeasurableSet (cosetImage H K.toSubgroup g) :=
    (isOpen_cosetImage H K.isOpen g).measurableSet
  have hV (g : G) : 0 < νH (cosetImage H K.toSubgroup g) ∧
      νH (cosetImage H K.toSubgroup g) < ⊤ :=
    hνH.measure_pos_lt_top (isCompact_cosetImage H hK g) (isOpen_cosetImage H K.isOpen g)
      ⟨_, mem_cosetImage_self H K.toSubgroup g⟩
  have hzero (g' : G) (hg' : ∀ g ∈ T, leftQuotientMap H g' ∉ cosetImage H K.toSubgroup g)
      (q : LeftQuotient (Z.subgroupOf H)) : f (relativeLeftQuotientMap Z H g' q) = 0 :=
    relativeLeftQuotientMap_eq_zero_of_not_mem hZH f hsupp
      (by simpa only [Set.mem_iUnion₂, not_exists] using hg') q
  let a (g : G) : ℝ≥0∞ := ∫⁻ q, ‖f (relativeLeftQuotientMap Z H g q)‖ₑ ∂νZH
  let A (p : LeftQuotient H) : ℝ≥0∞ :=
    ∑ g ∈ T, (cosetImage H K.toSubgroup g).indicator (fun _ => a g) p
  have hA (g' : G) : A (leftQuotientMap H g') =
      ∫⁻ q, ‖f (relativeLeftQuotientMap Z H g' q)‖ₑ ∂νZH := by
    refine sum_indicator_cosetImage_apply K.toSubgroup hT a (fun g _ hg => ?_) fun hout => ?_
    · obtain ⟨h, hh⟩ := exists_relativeLeftQuotientMap_eq_of_mem_cosetImage K f hinv hg
      simp_rw [hh]
      exact ((hνZH.right_invariant h).lintegral_comp_emb
        (rightTranslate (Z.subgroupOf H) h).toMeasurableEquiv.measurableEmbedding
        (fun q => ‖f (relativeLeftQuotientMap Z H g q)‖ₑ)).symm
    · simp_rw [hzero g' hout, enorm_zero, lintegral_zero]
  have hlint : ∫⁻ p, A p ∂νH = ∑ g ∈ T, a g * νH (cosetImage H K.toSubgroup g) := by
    rw [lintegral_finsetSum' _ fun g _ => aemeasurable_const.indicator (hVm g)]
    exact Finset.sum_congr rfl fun g _ => lintegral_indicator_const (hVm g) _
  have hi : Integrable f νZ ↔
      ∀ g ∈ T, Integrable (fun q => f (relativeLeftQuotientMap Z H g q)) νZH := by
    rw [hνZ.integrable_in_stages_iff hZ hH hZH hμZ hνH hνZH f hf A hA, hlint, ENNReal.sum_lt_top]
    refine forall₂_congr fun g _ => ?_
    have hm : StronglyMeasurable (fun q => f (relativeLeftQuotientMap Z H g q)) :=
      hf.comp_measurable (continuous_relativeLeftQuotientMap Z H g).measurable
    rw [Integrable, hasFiniteIntegral_iff_enorm]
    simp only [hm.aestronglyMeasurable, true_and]
    exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_left h.ne (hV g).1.ne',
      fun h => ENNReal.mul_lt_top h (hV g).2⟩
  refine ⟨hi, fun hfi => ?_⟩
  let b (g : G) : E := ∫ q, f (relativeLeftQuotientMap Z H g q) ∂νZH
  let B (p : LeftQuotient H) : E :=
    ∑ g ∈ T, (cosetImage H K.toSubgroup g).indicator (fun _ => b g) p
  have hB (g' : G) : B (leftQuotientMap H g') =
      ∫ q, f (relativeLeftQuotientMap Z H g' q) ∂νZH := by
    refine sum_indicator_cosetImage_apply K.toSubgroup hT b (fun g _ hg => ?_) fun hout => ?_
    · obtain ⟨h, hh⟩ := exists_relativeLeftQuotientMap_eq_of_mem_cosetImage K f hinv hg
      simp_rw [hh]
      exact ((hνZH.right_invariant h).integral_comp
        (rightTranslate (Z.subgroupOf H) h).toMeasurableEquiv.measurableEmbedding
        (fun q => f (relativeLeftQuotientMap Z H g q))).symm
    · simp_rw [hzero g' hout, integral_zero]
  rw [hνZ.integral_in_stages hZ hH hZH hμZ hνH hνZH f hf hfi B hB, integral_finsetSum]
  · exact Finset.sum_congr rfl fun g _ => integral_indicator_const _ (hVm g)
  · intro g _
    exact (integrable_indicator_iff (hVm g)).2 (integrableOn_const (hV g).2.ne)

end InStages

end Langlands.QuotientIntegration

namespace Langlands.Endoscopy.Weighted.Unramified

open Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

/-- The finite outer sum: the representatives are chosen from the compact bound and the level
alone, and integration in stages over the transported inner quotient evaluates the integral. -/
theorem outerQuotient : OuterQuotientStatement.{u, w} := by
  intro G _ _ _ _ _ _ _ _ H dg _ O K hK S hS
  obtain ⟨T, hTS, hTd, hTc⟩ := exists_finset_cosetImage_cover H K hS
  refine ⟨T, hTS, hTd, hTc, ?_⟩
  intro D _ _ _ _ _ _ _ _ Z A dd _ e R L P F hF hsupp hinv
  -- The identification `e` carries `A` onto `Z ∩ H`.
  have hAZ (x : D) : e x ∈ Z.subgroupOf H ↔ x ∈ A := by
    rw [Subgroup.mem_subgroupOf]
    constructor
    · intro hx
      let a : A := P.i.symm ⟨(e x).val, hx⟩
      have h₁ : (e a.val).val = (e x).val := by
        rw [← P.comm a]
        simp only [a, ContinuousMulEquiv.apply_symm_apply]
      have h₂ : a.val = x := e.injective (Subtype.ext h₁)
      exact h₂ ▸ a.property
    · intro hx
      rw [← P.comm ⟨x, hx⟩]
      exact (P.i ⟨x, hx⟩).property
  let eH : A ≃ₜ* Z.subgroupOf H := subgroupContinuousMulEquiv e A (Z.subgroupOf H) hAZ
  let eQ : LeftQuotient A ≃ₜ LeftQuotient (Z.subgroupOf H) :=
    Homeomorph.Quotient.congr e.toHomeomorph (by
      intro a b
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change b * a⁻¹ ∈ A ↔ e b * (e a)⁻¹ ∈ Z.subgroupOf H
      rw [← map_inv, ← map_mul]
      exact (hAZ _).symm)
  have : (Measure.map eH L.dh).IsHaarMeasure := eH.isHaarMeasure_map L.dh
  have : (Measure.map eH L.dh).IsMulRightInvariant := isMulRightInvariant_map eH L.dh
  have hc := isCompatible_map_equiv e A (Z.subgroupOf H) eH (fun _ => rfl) eQ (fun _ => rfl)
    dd L.dh L.ν L.compat
  rw [P.large.map_eq] at hc
  have hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv P.sub)
      (Measure.map eH L.dh) = R.dh := by
    have hm₁ : Measurable (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv P.sub) :=
      (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv P.sub).continuous.measurable
    have hm₂ : Measurable eH := eH.continuous.measurable
    rw [Measure.map_map hm₁ hm₂]
    have hcomp : ⇑(HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv P.sub) ∘ ⇑eH =
        ⇑P.i := by
      funext a
      exact Subtype.ext (P.comm a).symm
    rw [hcomp, P.small.map_eq]
  -- Countability instances for the outer measures.
  have : LocallyCompactSpace H := O.closed.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : O.ν.Regular := O.compat.regular
  -- The fibers in the coordinates of `D`.
  have hfib (g : G) : (fun q => F (relativeLeftQuotientMap Z H g q)) ∘ eQ =
      outerFiber e F g := by
    funext q
    change F (relativeLeftQuotientMap Z H g (eQ q)) = F (leftQuotientMap Z ((e q.out).val * g))
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hsupp' : Function.support F ⊆
      leftQuotientProjection P.sub ⁻¹' ⋃ g ∈ T, cosetImage H K.toSubgroup g :=
    hsupp.trans (Set.preimage_mono fun p hp => by
      obtain ⟨g, hg, hpg⟩ := hTc p hp
      exact Set.mem_iUnion₂.2 ⟨g, hg, hpg⟩)
  obtain ⟨hi, hI⟩ := integrable_and_integral_eq_sum_cosetImage_in_stages
    (μG := dg) (μH := O.dh) (μZ := R.dh) (μZH := Measure.map eH L.dh)
    (νZ := R.ν) (νH := O.ν) (νZH := Measure.map eQ L.ν)
    R.closed O.closed P.sub hμZ R.compat O.compat hc K hK T hTd F hF hsupp' hinv
  refine ⟨hi.trans (forall₂_congr fun g _ => ?_), fun hFi => ?_⟩
  · rw [← hfib g]
    exact integrable_map_equiv eQ.toMeasurableEquiv _
  · rw [hI hFi]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hfib g, Complex.real_smul, mul_comm]
    congr 1
    exact integral_map_equiv eQ.toMeasurableEquiv _

end Langlands.Endoscopy.Weighted.Unramified
