import Langlands.Stabilization.Global.HeckeVisibility
import Langlands.Stabilization.Global.HeckeLocalCharacter
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Stabilization.Spectral.OutsideLevels

/-! # Partition of the ordinary isotypic parts by radius and outside Hecke class -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical InnerProductSpace Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe r

/-- A nonzero fixed vector has a nonzero projection to some irreducible of its type. -/
theorem exists_fixed_representative {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (E : isotypicParts ρ hρ) {K : Set G}
    (hv : fixedIn ρ E.val K ≠ ⊥) :
    ∃ W, IsIrreducibleSubrepresentation ρ W ∧ isotypicPart ρ hρ W = E.val ∧
      fixedIn ρ W K ≠ ⊥ := by
  obtain ⟨V, hV, he⟩ := E.property
  obtain ⟨y, ⟨hy, hfix⟩, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  have hp : ∃ W ∈ equivalentIrreducibles (boundedAction ρ hρ) V, ∃ x ∈ W, ⟪x, y⟫_ℂ ≠ 0 := by
    by_contra! hn
    have hle : sSup (equivalentIrreducibles (boundedAction ρ hρ) V) ≤ (ℂ ∙ y)ᗮ :=
      sSup_le fun W hW x hx => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hn W hW x hx)
    have hh : isotypicPart ρ hρ V ≤ (ℂ ∙ y)ᗮ :=
      Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [he] at hh
    exact hne (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (hh hy)))
  obtain ⟨W, hW, x, hx, hxy⟩ := hp
  have hw := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).mp hW.1
  let : CompleteSpace W := hw.1.completeSpace_coe
  refine ⟨W, hw, ((isotypicPart_eq_iff hρ hV hw).mpr hW).symm.trans he, ?_⟩
  have hm : W.starProjection y ∈ fixedIn ρ W K := by
    refine ⟨W.starProjection_apply_mem _, fun k hk => ?_⟩
    rw [← starProjection_map_comm ρ hρ hw.2.2.1, hfix k hk]
  intro hz
  rw [hz, Submodule.mem_bot] at hm
  have ho := W.sub_starProjection_mem_orthogonal y
  rw [hm, sub_zero] at ho
  exact hxy (W.inner_right_of_mem_orthogonal hx ho)

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {S T : Finset (FinitePlace F)}

namespace HeckeDiscrete
variable (D : HeckeDiscrete X) (J : HeckeJoint X S)
local notation "R" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive
local notation "hR" => norm_canonicalL2RightAction D.reductive

theorem visible_of_mem {E : D.Parts} {a : J.pairs} (ha : E ∈ J.ordinaryParts D.reductive a) :
    D.Visible S E := by
  obtain ⟨W, hW, he⟩ := ha
  obtain ⟨x, hx, hne, hf, -⟩ := hW.2.1
  have hxE : x ∈ E.val := he ▸ le_isotypicPart hR hW.1 hx
  have hm : x ∈ D.outsideFixed E.val S := ⟨hxE, hf⟩
  intro h
  change D.outsideFixed E.val S = ⊥ at h
  rw [h, Submodule.mem_bot] at hm
  exact hne hm

theorem pair_eq_of_common_part {E : D.Parts} {a b : J.pairs}
    (ha : E ∈ J.ordinaryParts D.reductive a) (hb : E ∈ J.ordinaryParts D.reductive b) :
    a = b := by
  have hc : IsCompact (outside (G := X.G) X.U.K S : Set (AdelicGroupPoints F X.G)) := by
    rw [← J.level]
    exact J.K.isCompact.image continuous_subtype_val
  obtain ⟨he, he'⟩ := Label.eq_of_common_part X.U.K S hR hc
    (AdelicLevels.eventually_mem X.U.K J.K J.level) (i := J.label a) (j := J.label b)
    (Z := E) ha hb
  apply Subtype.ext
  refine Prod.ext he (awayHeckeValue_injective (awayPoints F X.G S) J.K ?_)
  funext g
  by_cases hg : g ∈ awayPoints F X.G S
  · exact he' hg
  · simp only [awayHeckeValue, dite_eq_right hg]

theorem visible_iff_unique_pair (hc : J.Characters D.reductive) (hf : J.Full D.reductive)
    (E : D.Parts) : D.Visible S E ↔ ∃! a, E ∈ J.ordinaryParts D.reductive a := by
  constructor
  · intro hv
    obtain ⟨W, hW, he, hw⟩ := exists_fixed_representative hR E hv
    obtain ⟨ν, χ, hs⟩ := hc W hW hw
    have hm := (mem_levelSelectedParts_iff_fixed D.reductive J.twist.smooth ν X.U.K S
      (awayHeckeValue (awayPoints F X.G S) J.K χ) E).mpr ⟨W, hs, he⟩
    let a : J.pairs := ⟨(ν, χ), hf (ν, χ) ⟨E, hm⟩⟩
    exact ⟨a, hm, fun b hb => D.pair_eq_of_common_part J (a := b) (b := a) hb hm⟩
  · rintro ⟨a, ha, -⟩
    exact D.visible_of_mem J ha

/-- Compare the two central actions on a common smooth vector and the two
outside actions on the same finite set of representatives at each remaining place. -/
private theorem nested_labels {P Q : Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ}
    (h : P = Q) (i : S ⊆ T) (a : Label F X.G P.1.smooth) (b : Label F X.G Q.1.smooth)
    {E : D.Parts} (ha : E ∈ a.parts X.U.K S R hR) (hb : E ∈ b.parts X.U.K T R hR) :
    P.2.imaginarySize a.ν = Q.2.imaginarySize b.ν ∧
    ∀ p ∉ T, ∀ g, a.c (atOnePlace F X.G p g) = b.c (atOnePlace F X.G p g) := by
  subst Q
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F X.G P.1.smooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F X.G P.1.smooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F P.1.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F X.G) := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨W, hw, he⟩ := E.property
  have heq : (⟨isotypicPart R hR W, W, hw, rfl⟩ : D.Parts) = E := Subtype.ext he
  rw [← heq] at ha hb
  unfold Label.parts at ha hb
  have h₁ := (isotypicPart_mem_selectedParts_iff hw).mp ha
  have h₂ := (isotypicPart_mem_selectedParts_iff hw).mp hb
  obtain ⟨y, hy, hne, hfix, hs⟩ := h₁.2.1
  constructor
  · apply congrArg P.2.imaginarySize
    apply AlgHom.ext
    intro z
    exact smul_left_injective ℂ hne ((h₁.2.2.1 z ⟨y, hs⟩ hy).symm.trans
      (h₂.2.2.1 z ⟨y, hs⟩ hy))
  intro p hp g
  have hp' : p ∉ S := fun h => hp (i h)
  obtain ⟨s, ht⟩ := exists_isDoubleCosetTransversal (X.U.K p).toSubgroup ⊤ (X.U.K p).toSubgroup
    (X.U.compact p) (X.U.K p).isOpen (by rw [top_inf_eq]) (Subgroup.mem_top g)
  rw [atOnePlace_eq_ofPlace]
  exact smul_left_injective ℂ hne ((h₁.2.2.2 _ (ofPlace_mem_away hp' g) _
    (X.U.transversal_ofPlace hp' ht) y hy hfix).symm.trans (h₂.2.2.2 _ (ofPlace_mem_away hp g) _
    (X.U.transversal_ofPlace hp ht) y hy (fun k hk => hfix k (outside_antitone X.U.K i hk))))

theorem compatible_pairs (hn : D.CommonNorms) {h : X.V ⊆ S} {k : X.V ⊆ T} (i : S ⊆ T)
    {E : D.Parts} {a : (D.level S h).pairs} {b : (D.level T k).pairs}
    (ha : E ∈ (D.level S h).ordinaryParts D.reductive a)
    (hb : E ∈ (D.level T k).ordinaryParts D.reductive b) :
    (D.level S h).radius a = (D.level T k).radius b ∧
    restrict i ((D.level S h).family a) = (D.level T k).family b := by
  obtain ⟨hr, hv⟩ := D.nested_labels (hn S h T k) i ((D.level S h).label a)
    ((D.level T k).label b) (E := E) ha hb
  refine ⟨hr, Subtype.ext ?_⟩
  have he : (restrict i ((D.level S h).family a)).val.value =
      ((D.level T k).family b).val.value := by
    funext p hp
    apply X.U.separates p (fun h => hp (k (X.good h)))
    funext g
    exact ((D.level S h).satake a p (fun hs => hp (i hs)) g).symm.trans
      ((hv p hp g).trans ((D.level T k).satake b p hp g))
  generalize (restrict i ((D.level S h).family a)).val = c,
    ((D.level T k).family b).val = d at he ⊢
  cases c
  cases d
  exact congrArg (HeckeSpectrum.Family.mk _) he

theorem selections (hn : D.CommonNorms) (hc : ∀ S h, (D.level S h).Characters D.reductive)
    (hf : ∀ S h, (D.level S h).Full D.reductive) : D.Selections where
  visible E := ((eventually_ge_atTop X.V).and (D.eventually_visible E)).exists
  selected S h E := D.visible_iff_unique_pair _ (hc S h) (hf S h) E
  compatible _ _ _ _ i _ _ _ ha hb := D.compatible_pairs hn i ha hb

omit [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] in
private theorem class_restrict (i : S ⊆ T) (a : X.U.CAAt X.D S) :
    classOf (restrict i a) = classOf a := by
  apply Subtype.ext
  apply Quotient.sound
  exact Eventually.of_forall fun _ _ _ => rfl

/-- The label in the global quotient is independent of the level of detection. -/
theorem radius_class_eq (sel : D.Selections) {h : X.V ⊆ S} {k : X.V ⊆ T}
    {E : D.Parts} {a : (D.level S h).pairs} {b : (D.level T k).pairs}
    (ha : E ∈ (D.level S h).ordinaryParts D.reductive a)
    (hb : E ∈ (D.level T k).ordinaryParts D.reductive b) :
    (D.level S h).radius a = (D.level T k).radius b ∧
      classOf ((D.level S h).family a) = classOf ((D.level T k).family b) := by
  have i : S ⊆ S ∪ T := Finset.subset_union_left
  have j : T ⊆ S ∪ T := Finset.subset_union_right
  have hv := D.visible_mono i (D.visible_of_mem _ ha)
  obtain ⟨c, hc, -⟩ := (sel.selected _ (h.trans i) E).mp hv
  obtain ⟨ra, ea⟩ := sel.compatible _ h _ (h.trans i) i E a c ha hc
  obtain ⟨rb, eb⟩ := sel.compatible _ k _ (h.trans i) j E b c hb hc
  refine ⟨ra.trans rb.symm, ?_⟩
  rw [← class_restrict i ((D.level S h).family a), ← class_restrict j ((D.level T k).family b),
    ea, eb]

variable {Q : Type r} (q : ↥(X.U.CA X.D) → Q)

theorem mem_parts_iff_of_selected (sel : D.Selections) {h : X.V ⊆ S} {E : D.Parts}
    {a : (D.level S h).pairs} (ha : E ∈ (D.level S h).ordinaryParts D.reductive a) (t : ℝ) (c : Q) :
    E ∈ D.parts q t c ↔ a ∈ (D.level S h).fibre (q ∘ classOf) t c := by
  constructor
  · rintro ⟨T, k, b, hb⟩
    obtain ⟨hr, he⟩ := D.radius_class_eq sel ha hb
    exact ⟨hr.trans b.property.1, (congrArg q he).trans b.property.2⟩
  · exact fun hm => ⟨S, h, ⟨a, hm⟩, ha⟩

theorem covers_of_selections (sel : D.Selections) (t : ℝ) (c : Q) : D.Covers q t c := by
  intro S h
  constructor
  · intro a b hn
    exact Set.disjoint_left.mpr fun _ ha hb => hn (Subtype.ext (D.pair_eq_of_common_part _ ha hb))
  intro E hv
  obtain ⟨a, ha, -⟩ := (sel.selected S h E.val).mp hv
  exact ⟨⟨a, (D.mem_parts_iff_of_selected q sel ha t c).mp E.property⟩, ha⟩

private theorem radius_nonneg (a : J.pairs) : 0 ≤ J.radius a := by
  obtain ⟨H, n, b, L, -, -, h⟩ := J.norms.spec
  obtain ⟨⟨Λ, hΛ⟩, hs⟩ := h a.val.1
  rw [HeckeJoint.radius, (hs Λ hΛ).2]
  exact Real.sqrt_nonneg _

theorem partition_of_selections (sel : D.Selections) : D.Partition q where
  cover := D.covers_of_selections q sel
  exhaustive E := by
    obtain ⟨S, h, hv⟩ := sel.visible E
    obtain ⟨a, ha, -⟩ := (sel.selected S h E).mp hv
    exact ⟨(D.level S h).radius a, q (classOf ((D.level S h).family a)), S, h,
      ⟨a, rfl, rfl⟩, ha⟩
  nonneg t c := by
    rintro ⟨E, S, h, a, _⟩
    rw [← a.property.1]
    exact radius_nonneg _ a.val
  disjoint t c t' c' hn := by
    apply Set.disjoint_left.mpr
    rintro E ⟨S, h, a, ha⟩ he
    have hm := (D.mem_parts_iff_of_selected q sel ha t' c').mp he
    exact hn (Prod.ext (a.property.1.symm.trans hm.1) (a.property.2.symm.trans hm.2))

end HeckeDiscrete

theorem heckePartition : HeckePartitionStatement.{r} := by
  intro F _ _ X _ _ D hn hc hf
  have sel := D.selections hn hc hf
  exact ⟨sel, fun {_} q => D.partition_of_selections q sel⟩

end Langlands.Stabilization.Global
