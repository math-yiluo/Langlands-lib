import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient

/-! # Holomorphic stalks and germs of scalar functions -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Opposite
open TopologicalSpace Topology
open scoped Classical

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

private def sectionExtension {U : Opens (complexPoints X)}
    (s : complexHolomorphicSections X U) (z : complexPoints X) : ℂ :=
  if h : z ∈ U then s.1 ⟨z, h⟩ else 0

private theorem sectionExtension_eq {U : Opens (complexPoints X)}
    (s : complexHolomorphicSections X U) {z : complexPoints X} (hz : z ∈ U) :
    sectionExtension s z = s.1 ⟨z, hz⟩ :=
  dite_eq_left hz

private def sectionGermMap (x : complexPoints X) (U : Opens (complexPoints X)) (hx : x ∈ U) :
    complexHolomorphicSections X U →+* Germ (𝓝 x) ℂ where
  toFun s := (sectionExtension s : Germ (𝓝 x) ℂ)
  map_one' := by
    change (sectionExtension (1 : complexHolomorphicSections X U) : Germ (𝓝 x) ℂ) =
      ↑(1 : complexPoints X → ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    rw [sectionExtension_eq _ hz]
    rfl
  map_mul' s t := by
    change (sectionExtension (s * t) : Germ (𝓝 x) ℂ) =
      (sectionExtension s : Germ (𝓝 x) ℂ) * (sectionExtension t : Germ (𝓝 x) ℂ)
    rw [← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    simp only [Pi.mul_apply, sectionExtension_eq _ hz]
    rfl
  map_zero' := by
    change (sectionExtension (0 : complexHolomorphicSections X U) : Germ (𝓝 x) ℂ) =
      ↑(0 : complexPoints X → ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    rw [sectionExtension_eq _ hz]
    rfl
  map_add' s t := by
    change (sectionExtension (s + t) : Germ (𝓝 x) ℂ) =
      (sectionExtension s : Germ (𝓝 x) ℂ) + (sectionExtension t : Germ (𝓝 x) ℂ)
    rw [← Germ.coe_add]
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    simp only [Pi.add_apply, sectionExtension_eq _ hz]
    rfl

private def germCocone (x : complexPoints X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ complexHolomorphicPresheaf X) where
  pt := CommRingCat.of (Germ (𝓝 x) ℂ)
  ι :=
    { app := fun U => CommRingCat.ofHom (sectionGermMap x U.unop.1 U.unop.2)
      naturality := by
        intro U V i
        ext s
        let j : V.unop.1 ⟶ U.unop.1 := i.unop
        change (sectionExtension (complexHolomorphicRestrict j s) : Germ (𝓝 x) ℂ) =
          (sectionExtension s : Germ (𝓝 x) ℂ)
        apply Germ.coe_eq.mpr
        filter_upwards [V.unop.1.isOpen.mem_nhds V.unop.2] with z hz
        have hzu : z ∈ U.unop.1 := j.le hz
        exact (sectionExtension_eq (complexHolomorphicRestrict j s) hz).trans
          (sectionExtension_eq s hzu).symm }

/-- View a germ in the scalar holomorphic stalk as a germ of a function. -/
def complexHolomorphicStalkToGerm (x : complexPoints X) :
    (complexHolomorphicPresheaf X).stalk x →+* Germ (𝓝 x) ℂ :=
  (colimit.desc _ (germCocone x)).hom

private theorem complexHolomorphicStalkToGerm_germ (x : complexPoints X)
    {U : Opens (complexPoints X)} (hx : x ∈ U) (s : complexHolomorphicSections X U) :
    complexHolomorphicStalkToGerm x ((complexHolomorphicPresheaf X).germ U x hx s) =
      (sectionExtension s : Germ (𝓝 x) ℂ) := by
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (germCocone x) (op (⟨U, hx⟩ : OpenNhds x))) s

theorem complexHolomorphicStalkToGerm_injective (x : complexPoints X) :
    Function.Injective (complexHolomorphicStalkToGerm x) := by
  let F := complexHolomorphicPresheaf X
  intro s t hst
  obtain ⟨U, hxU, a, rfl⟩ := F.exists_germ_eq s
  obtain ⟨V, hxV, b, rfl⟩ := F.exists_germ_eq t
  rw [complexHolomorphicStalkToGerm_germ x hxU a,
    complexHolomorphicStalkToGerm_germ x hxV b] at hst
  have he := Germ.coe_eq.mp hst
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp
    ((he.and (U.isOpen.mem_nhds hxU)).and (V.isOpen.mem_nhds hxV))
  let W' : Opens (complexPoints X) := ⟨W, hWo⟩
  let iU : W' ⟶ U := homOfLE fun z hz => (hW hz).1.2
  let iV : W' ⟶ V := homOfLE fun z hz => (hW hz).2
  rw [← F.germ_res_apply iU x hxW a, ← F.germ_res_apply iV x hxW b]
  congr 1
  apply Subtype.ext
  funext z
  have h := (hW z.2).1.1
  rw [sectionExtension_eq a (iU.le z.2), sectionExtension_eq b (iV.le z.2)] at h
  exact h

theorem exists_isComplexAnalyticAt_stalkToGerm {x : complexPoints X}
    (s : (complexHolomorphicPresheaf X).stalk x) :
    ∃ f : complexPoints X → ℂ, IsComplexAnalyticAt f x ∧
      complexHolomorphicStalkToGerm x s = (f : Germ (𝓝 x) ℂ) := by
  obtain ⟨U, hx, a, rfl⟩ := (complexHolomorphicPresheaf X).exists_germ_eq s
  obtain ⟨f, hf, he⟩ := a.2 ⟨x, hx⟩
  refine ⟨f, hf, ?_⟩
  rw [complexHolomorphicStalkToGerm_germ x hx a]
  apply Germ.coe_eq.mpr
  filter_upwards [he, U.isOpen.mem_nhds hx] with z hz hzU
  rw [sectionExtension_eq a hzU, hz hzU]

theorem IsComplexAnalyticAt.exists_stalkToGerm {x : complexPoints X}
    {f : complexPoints X → ℂ} (hf : IsComplexAnalyticAt f x) :
    ∃ s : (complexHolomorphicPresheaf X).stalk x,
      complexHolomorphicStalkToGerm x s = (f : Germ (𝓝 x) ℂ) := by
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp hf.eventually
  let U : Opens (complexPoints X) := ⟨W, hWo⟩
  let a : complexHolomorphicSections X U :=
    ⟨fun z => f z.1, fun z => ⟨f, hW z.2, Eventually.of_forall fun _ _ => rfl⟩⟩
  refine ⟨(complexHolomorphicPresheaf X).germ U x hxW a, ?_⟩
  rw [complexHolomorphicStalkToGerm_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [U.isOpen.mem_nhds hxW] with z hz
  exact sectionExtension_eq a hz

/-- The map on holomorphic stalks acts by composition on function germs. -/
theorem complexHolomorphicStalkToGerm_stalkMap (i : X ⟶ Y) (x : complexPoints X)
    (s : (complexHolomorphicPresheaf Y).stalk (complexPointMap i x)) :
    complexHolomorphicStalkToGerm x ((complexRingedSpaceMap i).hom.stalkMap x s) =
      (complexHolomorphicStalkToGerm (complexPointMap i x) s).compTendsto
        (complexPointMap i) (complexPointMap i).hom.continuous.continuousAt := by
  obtain ⟨U, hx, a, rfl⟩ := (complexHolomorphicPresheaf Y).exists_germ_eq s
  let V := (Opens.map (complexPointMap i)).obj U
  change complexHolomorphicStalkToGerm x ((complexRingedSpaceMap i).hom.stalkMap x
    ((complexRingedSpace Y).presheaf.germ U ((complexRingedSpaceMap i).hom.base x) hx a)) = _
  rw [PresheafedSpace.stalkMap_germ_apply (complexRingedSpaceMap i).hom U x hx a]
  change complexHolomorphicStalkToGerm x ((complexHolomorphicPresheaf X).germ V x hx
    (complexHolomorphicSectionsPullback i U a)) = _
  rw [complexHolomorphicStalkToGerm_germ x hx (complexHolomorphicSectionsPullback i U a),
    complexHolomorphicStalkToGerm_germ (complexPointMap i x) hx a]
  change (sectionExtension (complexHolomorphicSectionsPullback i U a) : Germ (𝓝 x) ℂ) =
    (sectionExtension a ∘ complexPointMap i : complexPoints X → ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [V.isOpen.mem_nhds hx] with z hz
  exact (sectionExtension_eq (complexHolomorphicSectionsPullback i U a) hz).trans
    (sectionExtension_eq a (show complexPointMap i z ∈ U from hz)).symm

/-- The germ of an analytified regular function is its germ as a scalar function. -/
theorem complexHolomorphicStalkToGerm_analytification (x : complexPoints X)
    {U : X.left.Opens} (hx : x ∈ complexZariskiOpen X U) (s : Γ(X.left, U)) :
    complexHolomorphicStalkToGerm x ((complexAnalytificationMap X).hom.stalkMap x
      (X.left.presheaf.germ U (complexPointToScheme X x) hx s)) =
      (complexLocalValue X U s : Germ (𝓝 x) ℂ) := by
  change complexHolomorphicStalkToGerm x ((complexAnalytificationMap X).hom.stalkMap x
    (X.left.presheaf.germ U ((complexAnalytificationMap X).hom.base x) hx s)) = _
  rw [PresheafedSpace.stalkMap_germ_apply (complexAnalytificationMap X).hom U x hx s]
  change complexHolomorphicStalkToGerm x ((complexHolomorphicPresheaf X).germ
    (complexZariskiOpen X U) x hx (complexAnalytification X U s)) = _
  rw [complexHolomorphicStalkToGerm_germ x hx (complexAnalytification X U s)]
  apply Germ.coe_eq.mpr
  filter_upwards [(complexZariskiOpen X U).isOpen.mem_nhds hx] with z hz
  exact sectionExtension_eq (complexAnalytification X U s) hz

end Langlands.Cohomology.ArtinComparison
