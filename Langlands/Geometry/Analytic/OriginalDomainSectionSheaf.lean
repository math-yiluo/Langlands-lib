import Langlands.Geometry.Analytic.AtlasChartSectionDescent
import Langlands.Geometry.Analytic.OriginalDomainCompactCover
import Mathlib.CategoryTheory.Sites.Sheaf

/-! # The chart section algebra sheaf for the analytic domain topology -/

noncomputable section

open CategoryTheory Opposite Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.IndexedAffinoidAtlas.OriginalChartDomain

open IndexedAffinoidAtlas.ChartSections

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Type v} [TopologicalSpace X] {a : IndexedAffinoidAtlas.{u, v, w} K X}

/-- The affinoid atlas on the actual domain, with all contained
original charts and their full algebras. -/
abbrev domainAtlas (D : OriginalChartDomain a) :=
  a.subspaceAtlas D.carrier D.is_domain

/-- The ring of section families on the domain's contained chart net. -/
abbrev Sections (D : OriginalChartDomain a) := (domainAtlas D).ChartSections

private abbrev containedChart {D E : OriginalChartDomain a} (h : D ≤ E)
    (i : (domainAtlas D).Index) : (domainAtlas E).Index :=
  ⟨i.val, i.property.trans h⟩

/-- The restriction forgets the charts outside the smaller domain. -/
def sectionRestriction {D E : OriginalChartDomain a} (h : D ≤ E) :
    Sections E →ₐ[K] Sections D where
  toFun s := ⟨fun i => eval (a := domainAtlas E) (containedChart h i) s, fun i j hij =>
    s.restriction_eval (containedChart h i) (containedChart h j)
      (a.subspaceChart_subset E.carrier _ _ (a.chart_subset_of_subspaceSubset D.carrier i j hij))⟩
  map_zero' := ChartSections.ext fun _ => rfl
  map_one' := ChartSections.ext fun _ => rfl
  map_add' _ _ := ChartSections.ext fun _ => rfl
  map_mul' _ _ := ChartSections.ext fun _ => rfl
  commutes' _ := ChartSections.ext fun _ => rfl

/-- Sections on the analytic domain site with the original bounded maps. -/
def sectionPresheaf (a : IndexedAffinoidAtlas.{u, v, w} K X) :
    (OriginalChartDomain a)ᵒᵖ ⥤ CommAlgCat.{max u w} K where
  obj D := CommAlgCat.of K (Sections D.unop)
  map f := CommAlgCat.ofHom (sectionRestriction (leOfHom f.unop))
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => ChartSections.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => ChartSections.ext fun _ => rfl)

private abbrev chartArrow {D : OriginalChartDomain a} (i : (domainAtlas D).Index) :
    ofChart i.val ⟶ D :=
  homOfLE i.property

private abbrev greatestIndex (i : a.Index) : (domainAtlas (ofChart i)).Index :=
  ⟨i, Subset.rfl⟩

/-- Original chart domains retain their entire affinoid algebra. -/
def sectionsChartEquiv (i : a.Index) : Sections (ofChart i) ≃ₐ[K] a.algebra i :=
  greatestChartEquiv (a := domainAtlas (ofChart i)) (greatestIndex i)
    (fun j => a.subspaceChart_subset (ofChart i).carrier j (greatestIndex i) j.property)

variable {D : OriginalChartDomain a}

private def selected (R : Sieve D) (i : (domainAtlas D).Index) : Prop :=
  R (chartArrow i)

private theorem selected_refines (R : Sieve D) (hR : IsCovering R) :
    (domainAtlas D).IsLocallyRefiningSelection (selected R) := by
  let originalFamily := range fun i : a.SubspaceChart D.carrier => range (a.chart i.val)
  have hAmbient : AtlasTopology.LocallyRefines (sieveChartFamily R) originalFamily := by
    rintro U ⟨i, rfl⟩ x hx
    let f : ofChart i.val ⟶ D := homOfLE i.property
    have hsub : sieveChartFamily (R.pullback f) ⊆ sieveChartFamily R := by
      rintro V ⟨c, rfl⟩
      exact ⟨⟨⟨c.val.val, c.val.property.trans i.property⟩, c.property⟩, rfl⟩
    exact ((hR.pullback f).sieveChartFamily.mono hsub Subset.rfl) _ (mem_singleton _) x hx
  apply (hAmbient.restrict D.carrier).mono
  · rintro V ⟨_, ⟨c, rfl⟩, _, rfl⟩
    exact ⟨⟨c.val, c.property⟩, a.range_subspaceChart D.carrier c.val⟩
  · rintro V ⟨i, rfl⟩
    exact ⟨range (a.chart i.val), ⟨i, rfl⟩, i.property, a.range_subspaceChart D.carrier i⟩

set_option maxHeartbeats 500000 in
/-- Matching section families on a covering sieve glue in the original
chart section algebra of its target domain. -/
theorem sectionUnderlying_isSheaf :
    Presieve.IsSheaf (quasinetTopology a)
      (sectionPresheaf a ⋙ forget (CommAlgCat.{max u w} K)) := by
  intro D R hR x hx
  let hP := selected_refines R hR
  let b := (domainAtlas D).subatlas (selected R) hP
  let E := refinementEquiv (domainAtlas D) (selected R) hP
  let y : b.ChartSections := ⟨fun i =>
    eval (a := domainAtlas (ofChart i.val.val)) (greatestIndex i.val.val)
      (x (chartArrow i.val) i.property), fun i j hij => by
        have h := a.chart_subset_of_subspaceSubset D.carrier i.val j.val hij
        let g : ofChart i.val.val ⟶ ofChart j.val.val := homOfLE h
        have he := hx (𝟙 (ofChart i.val.val)) g i.property j.property (Subsingleton.elim _ _)
        have hv := congrArg (eval (a := domainAtlas (ofChart i.val.val)) (greatestIndex i.val.val)) he
        change eval (a := domainAtlas (ofChart i.val.val)) (greatestIndex i.val.val)
            (x (chartArrow i.val) i.property) =
          eval (a := domainAtlas (ofChart j.val.val)) ⟨i.val.val, h⟩
            (x (chartArrow j.val) j.property) at hv
        exact ((x (chartArrow j.val) j.property).restriction_eval
          ⟨i.val.val, h⟩ (greatestIndex j.val.val)
          (a.subspaceChart_subset (ofChart j.val.val).carrier _ _ h)).trans hv.symm⟩
  let s := E.symm y
  refine ⟨s, ?_, ?_⟩
  · intro V f hf
    change sectionRestriction (leOfHom f) s = x f hf
    apply ChartSections.ext
    intro i
    let j := containedChart (leOfHom f) i
    have hj : selected R j := R.downward_closed hf (chartArrow i)
    let c : b.Index := ⟨j, hj⟩
    have hs := congrArg (eval (a := b) c) (E.apply_symm_apply y)
    change eval (a := domainAtlas D) j s =
      eval (a := domainAtlas (ofChart i.val)) (greatestIndex i.val) (x (chartArrow j) hj) at hs
    have he := hx (𝟙 (ofChart i.val)) (chartArrow i) hj hf (Subsingleton.elim _ _)
    have hv := congrArg (eval (a := domainAtlas (ofChart i.val)) (greatestIndex i.val)) he
    change eval (a := domainAtlas (ofChart i.val)) (greatestIndex i.val) (x (chartArrow j) hj) =
      eval (a := domainAtlas V) i (x f hf) at hv
    exact hs.trans hv
  · intro t ht
    apply E.injective
    rw [E.apply_symm_apply]
    apply ChartSections.ext
    intro c
    have h := ht (chartArrow c.val) c.property
    exact congrArg (eval (a := domainAtlas (ofChart c.val.val)) (greatestIndex c.val.val)) h

/-- The full compatible chart sections are a sheaf on the quasinet domain site. -/
theorem sectionPresheaf_isSheaf :
    Presheaf.IsSheaf (quasinetTopology a) (sectionPresheaf a) := by
  intro B D R hR x hx
  let h := sectionUnderlying_isSheaf (a := a) R hR
  let y (b : B) : Presieve.FamilyOfElements
      (sectionPresheaf a ⋙ forget (CommAlgCat.{max u w} K)) (R : Presieve D) :=
    fun _ f hf => (x f hf).hom b
  have hy (b : B) : (y b).Compatible := by
    intro _ _ W f g _ _ hf hg he
    exact congrArg (fun p : B ⟶ CommAlgCat.of K (Sections W) => p.hom b) (hx f g hf hg he)
  let glue (b : B) : Sections D := h.amalgamate (y b) (hy b)
  have hglue (b : B) {V : OriginalChartDomain a} (f : V ⟶ D) (hf : R f) :
      sectionRestriction (leOfHom f) (glue b) = (x f hf).hom b :=
    h.valid_glue (hy b) f hf
  have hsep {s t : Sections D}
      (he : ∀ ⦃V : OriginalChartDomain a⦄ ⦃f : V ⟶ D⦄ (_ : R f),
        sectionRestriction (leOfHom f) s = sectionRestriction (leOfHom f) t) : s = t :=
    h.isSeparatedFor.ext he
  let p : B →ₐ[K] Sections D := {
    toFun := glue
    map_zero' := by
      apply hsep
      intro V f hf
      simp only [hglue 0 f hf, map_zero]
    map_one' := by
      apply hsep
      intro V f hf
      simp only [hglue 1 f hf, map_one]
    map_add' := fun x₁ x₂ => by
      apply hsep
      intro V f hf
      simp only [map_add, hglue _ f hf]
    map_mul' := fun x₁ x₂ => by
      apply hsep
      intro V f hf
      simp only [map_mul, hglue _ f hf]
    commutes' := fun c => by
      apply hsep
      intro V f hf
      simp only [hglue _ f hf, AlgHom.commutes]
      rfl }
  refine ⟨CommAlgCat.ofHom p, ?_, ?_⟩
  · intro V f hf
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun b => hglue b f hf
  · intro q hq
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro b
    apply hsep
    intro V f hf
    exact (congrArg (fun r : B ⟶ CommAlgCat.of K (Sections V) => r.hom b) (hq f hf)).trans
      (hglue b f hf).symm

/-- The structural sheaf of the chart net, with the original bounded
restriction data on its affinoid charts. -/
def sectionSheaf (a : IndexedAffinoidAtlas.{u, v, w} K X) :
    Sheaf (quasinetTopology a) (CommAlgCat.{max u w} K) :=
  ⟨sectionPresheaf a, sectionPresheaf_isSheaf⟩

end Langlands.Analytic.IndexedAffinoidAtlas.OriginalChartDomain
