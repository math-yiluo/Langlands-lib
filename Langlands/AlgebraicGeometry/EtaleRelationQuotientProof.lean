import Langlands.AlgebraicGeometry.EtaleRelationQuotient
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Geometric presentations of étale quotient sheaves

The stalk computation uses the filtered colimit over pointed neighbourhoods.
Comparison uses the fact that an epimorphism of abelian sheaves is
the cokernel of its kernel.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Limits

universe u

namespace Langlands.AlgebraicGeometry.EtaleRelationQuotient

variable {X : Scheme.{u}} {M : Type u} [AddCommGroup M]
variable {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ X)

section Representatives

variable (Φ : GrothendieckTopology.Point.{u} X.smallEtaleTopology)
  (A : AddCommGrpCat.{u})

/-- A common refinement identifies the two maps from the constant group. -/
private lemma const_eq (U : X.Etale) (t : Φ.fiber.obj U) (V : X.Etale) (v : Φ.fiber.obj V) :
    Φ.toPresheafFiber U t ((Functor.const X.Etaleᵒᵖ).obj A) =
      Φ.toPresheafFiber V v ((Functor.const X.Etaleᵒᵖ).obj A) := by
  obtain ⟨W, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk U t)
    (Φ.fiber.elementsMk V v)
  have e (Y : Φ.fiber.Elements) (a : W ⟶ Y) :
      Φ.toPresheafFiber W.obj W.val ((Functor.const X.Etaleᵒᵖ).obj A) =
        Φ.toPresheafFiber Y.obj Y.val ((Functor.const X.Etaleᵒᵖ).obj A) := by
    refine (Category.id_comp _).symm.trans ?_
    simpa only [Functor.const_obj_map, a.map_val] using!
      Φ.toPresheafFiber_w a.hom W.val ((Functor.const X.Etaleᵒᵖ).obj A)
  exact (e _ f).symm.trans (e _ g)

private lemma const_surjective (U : X.Etale) (t : Φ.fiber.obj U) :
    Function.Surjective (Φ.toPresheafFiber U t ((Functor.const X.Etaleᵒᵖ).obj A)) := by
  intro x
  obtain ⟨V, v, m, hm⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := (Functor.const X.Etaleᵒᵖ).obj A) x
  rw [const_eq Φ A U t V v]
  exact ⟨m, hm⟩

private lemma quotient_eq (N : X → AddSubgroup M)
    (U : X.Etale) (t : Φ.fiber.obj U) (V : X.Etale) (v : Φ.fiber.obj V) :
    (project N).app (op U) ≫ Φ.toPresheafFiber U t (presheaf N) =
      (project N).app (op V) ≫ Φ.toPresheafFiber V v (presheaf N) := by
  rw [← Φ.toPresheafFiber_naturality, ← Φ.toPresheafFiber_naturality,
    const_eq Φ _ U t V v]

private lemma quotient_surjective (N : X → AddSubgroup M) (U : X.Etale) (t : Φ.fiber.obj U) :
    Function.Surjective ((project N).app (op U) ≫ Φ.toPresheafFiber U t (presheaf N)) := by
  intro x
  obtain ⟨V, v, z, hz⟩ := Φ.toPresheafFiber_jointly_surjective (P := presheaf N) x
  rw [quotient_eq Φ N U t V v]
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective (common N V) z
  exact ⟨m, hz⟩

end Representatives

private lemma mem_relation {N : X → AddSubgroup M} {m : M}
    (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) (h : m ∈ common N U) :
    m ∈ N (s (IsLocalRing.closedPoint K)) := by
  obtain ⟨u, hu⟩ := Scheme.pointSmallEtaleFiberObjToPreimage s
    (show s default = s (IsLocalRing.closedPoint K) from congrArg s (Subsingleton.elim ..)) t
  change U.hom u = s (IsLocalRing.closedPoint K) at hu
  rw [← hu]
  exact (iInf_le (fun y : U.left => N (U.hom y)) u : common N U ≤ _) h

private lemma relation_neighborhood {N : X → AddSubgroup M} (hN : OpenRelations N) {m : M}
    (hm : m ∈ N (s (IsLocalRing.closedPoint K))) :
    ∃ V : X.Etale, Nonempty ((Scheme.pointSmallEtale s).fiber.obj V) ∧ m ∈ common N V := by
  let O : X.Opens := ⟨_, hN m⟩
  have hs : Set.range s ⊆ Set.range O.ι := by
    rw [O.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    exact hm
  let V : X.Etale := MorphismProperty.Over.mk ⊤ O.ι inferInstance
  have hl := IsOpenImmersion.lift_fac O.ι s hs
  refine ⟨V, ⟨Over.homMk _ hl⟩, ?_⟩
  rw [common, AddSubgroup.mem_iInf]
  change ∀ y : O, m ∈ N (O.ι y)
  exact fun y => y.property

private lemma quotient_zero_iff {N : X → AddSubgroup M} (hN : OpenRelations N)
    (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) (m : M) :
    ((project N).app (op U) ≫ (Scheme.pointSmallEtale s).toPresheafFiber U t (presheaf N)) m = 0 ↔
      m ∈ N (s (IsLocalRing.closedPoint K)) := by
  let Φ := Scheme.pointSmallEtale s
  constructor
  · intro hm
    have he : Φ.toPresheafFiber U t (presheaf N) ((project N).app (op U) m) =
        Φ.toPresheafFiber U t (presheaf N) 0 := hm.trans (map_zero _).symm
    obtain ⟨V, f, v, _, hv⟩ := (Φ.toPresheafFiber_eq_iff' _ _ _ _).mp he
    rw [map_zero] at hv
    exact mem_relation s V v ((QuotientAddGroup.eq_zero_iff (N := common N V) m).mp hv)
  · intro hm
    obtain ⟨V, ⟨v⟩, hv⟩ := relation_neighborhood s hN hm
    have hz : (project N).app (op V) m = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := common N V) m).mpr hv
    rw [quotient_eq _ N U t V v, AddCommGrpCat.comp_apply, hz, map_zero]

private lemma germ_projection (N : X → AddSubgroup M)
    (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) :
    germ (projection N) s U t =
      ((project N).app (op U) ≫ (Scheme.pointSmallEtale s).toPresheafFiber U t (presheaf N)) ≫
      (Scheme.pointSmallEtale s).presheafFiber.map
        (toSheafify X.smallEtaleTopology (presheaf N)) := by
  rw [Category.assoc, GrothendieckTopology.Point.toPresheafFiber_naturality,
    ← Category.assoc, ← NatTrans.comp_app, toSheafify_naturality, NatTrans.comp_app,
    Category.assoc]
  rfl

/-- The quotient sheaf has the prescribed kernel on every geometric stalk. -/
theorem presents_projection {N : X → AddSubgroup M} (hN : OpenRelations N) :
    Presents N (projection N) := by
  intro K _ _ s U t
  rw [germ_projection]
  have h := ConcreteCategory.bijective_of_isIso
    ((Scheme.pointSmallEtale s).presheafFiber.map (toSheafify X.smallEtaleTopology (presheaf N)))
  refine ⟨h.2.comp (quotient_surjective _ N U t), ?_⟩
  ext m
  rw [AddMonoidHom.mem_ker, ← quotient_zero_iff s hN U t m]
  exact (map_eq_zero_iff _ h.1)

section Comparison

variable {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}

/-- Algebraic closures of the residue fields give enough points for detecting equality. -/
private lemma hom_ext (f g : F ⟶ G)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ X),
      (Scheme.pointSmallEtale s).sheafFiber.map f = (Scheme.pointSmallEtale s).sheafFiber.map g) :
    f = g := by
  let p (x : X) : Spec (CommRingCat.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (AlgebraicClosure (X.residueField x)))) ≫ X.fromSpecResidueField x
  have hp : ⋃ x, Set.range (p x) = Set.univ := by
    ext x
    refine iff_of_true (Set.mem_iUnion.mpr ⟨x, default, ?_⟩) (Set.mem_univ x)
    exact X.fromSpecResidueField_apply x _
  have hP := Scheme.isConservative_pointSmallEtale p hp
  apply (hP.jointlyFaithful AddCommGrpCat.{u}).map_injective
  rintro ⟨_, ⟨x⟩⟩
  exact h _ (p x)

/-- Take a germ in the constant presheaf and transport it along the sheafification unit. -/
private def constantGerm (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) :
    AddCommGrpCat.of M ⟶ (Scheme.pointSmallEtale s).sheafFiber.obj
      ((constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M)) :=
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M)
  (Scheme.pointSmallEtale s).toPresheafFiber U t P ≫
    (Scheme.pointSmallEtale s).presheafFiber.map (toSheafify X.smallEtaleTopology P)

private lemma constantGerm_surjective (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) :
    Function.Surjective (constantGerm (M := M) s U t) := by
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M)
  have h := ConcreteCategory.bijective_of_isIso
    ((Scheme.pointSmallEtale s).presheafFiber.map (toSheafify X.smallEtaleTopology P))
  exact h.2.comp (const_surjective _ (AddCommGrpCat.of M) U t)

variable {N N' : X → AddSubgroup M}
  {q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F}
  {r : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ G}

private lemma germ_eq (U : X.Etale) (t : (Scheme.pointSmallEtale s).fiber.obj U) :
    germ q s U t = constantGerm s U t ≫ (Scheme.pointSmallEtale s).sheafFiber.map q := by
  let Φ := Scheme.pointSmallEtale s
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M)
  change _ = (Φ.toPresheafFiber U t P ≫ Φ.presheafFiber.map
    (toSheafify X.smallEtaleTopology P)) ≫ Φ.presheafFiber.map q.hom
  rw [Φ.toPresheafFiber_naturality, Category.assoc]
  erw [Φ.toPresheafFiber_naturality q.hom]
  rfl

private lemma pointed : ∃ U, Nonempty ((Scheme.pointSmallEtale s).fiber.obj U) := by
  let a : (Scheme.pointSmallEtale s).fiber.Elements := IsCofiltered.nonempty.some
  exact ⟨a.obj, ⟨a.val⟩⟩

/-- Surjectivity on the given representatives implies epimorphy. -/
theorem Presents.epi (hq : Presents N q) : Epi q := by
  constructor
  intro R f g e
  apply hom_ext
  intro K _ _ s
  let Φ := Scheme.pointSmallEtale s
  obtain ⟨U, ⟨t⟩⟩ := pointed s
  have hs := (hq K s U t).1
  rw [germ_eq] at hs
  have : Epi (constantGerm s U t ≫ Φ.sheafFiber.map q) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr hs
  have := epi_of_epi (constantGerm s U t) (Φ.sheafFiber.map q)
  exact (cancel_epi (Φ.sheafFiber.map q)).mp (by rw [← Functor.map_comp, e, Functor.map_comp])

private lemma kernel_condition (hq : Presents N q) (hr : Presents N' r) (h : N ≤ N') :
    kernel.ι q ≫ r = 0 := by
  apply hom_ext
  intro K _ _ s
  let Φ := Scheme.pointSmallEtale s
  obtain ⟨U, ⟨t⟩⟩ := pointed s
  have hker : (germ q s U t).hom.ker ≤ (germ r s U t).hom.ker := by
    rw [(hq K s U t).2, (hr K s U t).2]
    exact h _
  rw [germ_eq, germ_eq] at hker
  have hz : Φ.sheafFiber.map (kernel.ι q) ≫ Φ.sheafFiber.map q = 0 := by
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
  rw [Functor.map_comp, Functor.map_zero]
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨m, hm⟩ := constantGerm_surjective (M := M) s U t (Φ.sheafFiber.map (kernel.ι q) x)
  have hm' : (constantGerm s U t ≫ Φ.sheafFiber.map q) m = 0 := by
    rw [AddCommGrpCat.comp_apply, hm, ← AddCommGrpCat.comp_apply, hz]
    rfl
  have hr' : (constantGerm s U t ≫ Φ.sheafFiber.map r) m = 0 := hker hm'
  rw [AddCommGrpCat.comp_apply, hm] at hr'
  exact hr'

/-- A larger family of relations gives a unique compatible quotient map. -/
theorem Presents.factor (hq : Presents N q) (hr : Presents N' r) (h : N ≤ N') :
    ∃! f : F ⟶ G, Epi f ∧ q ≫ f = r := by
  have := hq.epi
  have := hr.epi
  have e := Abelian.comp_epiDesc q r (kernel_condition hq hr h)
  exact ⟨_, ⟨epi_of_epi_fac e, e⟩, fun _ hf => (cancel_epi q).mp (hf.2.trans e.symm)⟩

/-- Two presentations with the same relations are uniquely isomorphic over the constant sheaf. -/
theorem Presents.iso (hq : Presents N q) (hr : Presents N r) :
    ∃! i : F ≅ G, q ≫ i.hom = r := by
  have := hq.epi
  have := hr.epi
  obtain ⟨f, _, hf⟩ := (hq.factor hr le_rfl).exists
  obtain ⟨g, _, hg⟩ := (hr.factor hq le_rfl).exists
  have hfg : f ≫ g = 𝟙 F := by
    rw [← cancel_epi q, ← Category.assoc, hf, hg, Category.comp_id]
  have hgf : g ≫ f = 𝟙 G := by
    rw [← cancel_epi r, ← Category.assoc, hg, hf, Category.comp_id]
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun _ hi => Iso.ext ((cancel_epi q).mp (hi.trans hf.symm))⟩

end Comparison

end Langlands.AlgebraicGeometry.EtaleRelationQuotient

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

/-- Quotient sheaves for open relations, their geometric presentation and comparison. -/
theorem etaleRelationQuotient : EtaleRelationQuotientStatement.{u} := by
  intro X M _ N hN
  have hp := presents_projection hN
  exact ⟨hp.epi, hp, fun _ _ hq => ⟨hq.epi, hp.iso hq⟩,
    fun _ hN' h => hp.factor (presents_projection hN') h⟩

end Langlands.AlgebraicGeometry
