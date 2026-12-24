import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Reductive.RelativeCentralProductParabolicInverse
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.SimplyConnected.CoverComparison
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Derived.Functoriality

/-! # Comparing Levi preimages in derived covers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme

universe u

variable {S : Scheme.{u}} {G H P R : GroupScheme S}

/-- The square exhibits `P` as the whole inverse image of `R` under `q`.
Both horizontal embeddings are monomorphisms on all test schemes. -/
structure LeviPreimage (q : H ⟶ G) (i : R ⟶ G) (j : P ⟶ H) (f : P ⟶ R) : Prop where
  mono : Mono i.hom.hom
  represents : ((SubgroupFunctor.range i).comap q).IsRepresentedBy j
  commutes : j ≫ q = f ≫ i

namespace LeviPreimage

variable {q : H ⟶ G} {i : R ⟶ G} {j : P ⟶ H} {f : P ⟶ R}
  (A : LeviPreimage q i j f)

include A in
theorem baseChange {S' : Scheme.{u}} (b : S' ⟶ S) :
    let B := GroupScheme.baseChange b
    LeviPreimage (B.map q) (B.map i) (B.map j) (B.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · have := A.mono
    change Mono ((Over.pullback b).map i.hom.hom)
    infer_instance
  · have h := A.represents.baseChange b
    rw [SubgroupFunctor.baseChange_comap, ← SubgroupFunctor.range_baseChangeHom] at h
    exact h
  · rw [← Functor.map_comp, A.commutes, Functor.map_comp]

include A in
/-- Restrict again inside the Levi, keeping the full inverse image. -/
theorem restrict {P₀ R₀ : GroupScheme S} {i₀ : R₀ ⟶ R} {j₀ : P₀ ⟶ P}
    {f₀ : P₀ ⟶ R₀} (B : LeviPreimage f i₀ j₀ f₀) :
    LeviPreimage q (i₀ ≫ i) (j₀ ≫ j) f₀ := by
  have := A.mono
  have := B.mono
  have := A.represents.1
  have := B.represents.1
  refine ⟨by rw [Grp.comp_hom_hom]; infer_instance,
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, ?_⟩, ?_⟩
  · ext T x
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ f₀.hom.hom, by
        rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
          Category.assoc, A.commutes, ← Category.assoc j₀ f, B.commutes, Category.assoc]⟩
    · rintro ⟨y, hy⟩
      have hx : x ∈ (SubgroupFunctor.range j).carrier T := by
        rw [A.represents.2, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
        exact ⟨y ≫ i₀.hom.hom, by rw [Category.assoc, ← Grp.comp_hom_hom]; exact hy⟩
      obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      have hz : z ∈ (SubgroupFunctor.range j₀).carrier T := by
        rw [B.represents.2, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
        refine ⟨y, (cancel_mono i.hom.hom).mp ?_⟩
        rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
          ← A.commutes, Grp.comp_hom_hom j q, ← Category.assoc z j.hom.hom q.hom.hom]
        exact hy
      obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hz
      exact ⟨u, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  · rw [Category.assoc, A.commutes, ← Category.assoc, B.commutes, Category.assoc]

include A in
theorem compare {P' : GroupScheme S} {j' : P' ⟶ H} {f' : P' ⟶ R}
    (B : LeviPreimage q i j' f') : ∃ e : P ≅ P', e.hom ≫ f' = f := by
  let e := A.represents.isoOfIsRepresentedBy B.represents
  have he : e.hom ≫ j' = j := A.represents.isoOfIsRepresentedBy_hom_comp B.represents
  have hi : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨A.mono, rfl⟩
  refine ⟨e, hi.hom_ext ?_⟩
  rw [Category.assoc, ← B.commutes, ← Category.assoc, he, A.commutes]

include A in
/-- An isomorphism of ambient arrows identifying the lower inclusion
induces an isomorphism upstairs over the common Levi. -/
theorem compareOver {G' H' P' : GroupScheme S} {q' : H' ⟶ G'} {i' : R ⟶ G'}
    {j' : P' ⟶ H'} {f' : P' ⟶ R} (B : LeviPreimage q' i' j' f')
    (e : G ≅ G') (a : H ≅ H') (ha : a.hom ≫ q' = q ≫ e.hom) (he : i ≫ e.hom = i') :
    ∃ t : P ≅ P', t.hom ≫ f' = f := by
  have C : LeviPreimage q' e.hom a.hom q := by
    refine ⟨by infer_instance, ⟨by infer_instance, ?_⟩, ha⟩
    ext T x
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    constructor
    · intro _
      exact ⟨(x ≫ q'.hom.hom) ≫ e.inv.hom.hom, by rw [Category.assoc, ← Grp.comp_hom_hom,
        Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]⟩
    · intro _
      exact ⟨x ≫ a.inv.hom.hom, by rw [Category.assoc, ← Grp.comp_hom_hom,
        Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]⟩
  have D := C.restrict A
  rw [he] at D
  exact D.compare B

section Field
variable {k : Type u} [Field k] {G₁ G₂ D₁ D₂ H₁ H₂ : GroupScheme (Spec (CommRingCat.of k))}
  {d₁ : D₁ ⟶ G₁} {d₂ : D₂ ⟶ G₂} {π₁ : H₁ ⟶ D₁} {π₂ : H₂ ⟶ D₂}

/-- Lift an ambient isomorphism first to the derived subgroups and then
to their simply connected covers. -/
theorem lift (c₁ : IsSimplyConnectedDerivedCover d₁ π₁)
    (c₂ : IsSimplyConnectedDerivedCover d₂ π₂) (e : G₁ ≅ G₂) :
    ∃ a : H₁ ≅ H₂, a.hom ≫ π₂ ≫ d₂ = (π₁ ≫ d₁) ≫ e.hom := by
  let h := c₁.isDerivedSubgroup
  let h' := c₂.isDerivedSubgroup
  let v : D₁ ≅ D₂ := {
    hom := h.map h' e.hom
    inv := h'.map h e.inv
    hom_inv_id := h.isRepresentedBy.hom_ext (by
      rw [Category.assoc, h'.map_comp, ← Category.assoc, h.map_comp, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp])
    inv_hom_id := h'.isRepresentedBy.hom_ext (by
      rw [Category.assoc, h.map_comp, ← Category.assoc, h'.map_comp, Category.assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp]) }
  have hv : v.hom ≫ d₂ = d₁ ≫ e.hom := h.map_comp h' e.hom
  refine ⟨c₁.isSimplyConnectedCover.isoOver c₂.isSimplyConnectedCover v, ?_⟩
  rw [← Category.assoc, IsSimplyConnectedCover.isoOver_hom_comp, Category.assoc,
    hv, Category.assoc]

end Field
end LeviPreimage
end Langlands.Endoscopy.Weighted
