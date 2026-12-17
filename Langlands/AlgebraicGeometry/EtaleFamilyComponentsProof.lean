import Langlands.AlgebraicGeometry.EtaleFamilyComponents
import Langlands.AlgebraicGeometry.EtaleRelationQuotientProof

/-!
# Sections of the quotient sheaf as locally realized component values

Equality of germs lets us replace sections locally by labels. Openness of
component equality lets us do the same for assignments given by families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient EtaleFamilyComponents

namespace EtaleFamilyComponents

variable {X : Scheme.{u}} {A : Geometric X → AddCommGrpCat.{v}}
  {U V W : X.Etale} {M : Type u} [AddCommGroup M]

private lemma restrict_comp (f : V ⟶ U) (g : W ⟶ V) (a : Values A U) :
    restrict g (restrict f a) = restrict (g ≫ f) a := by
  funext p t
  unfold restrict
  rw [Functor.map_comp]
  rfl

section Sections

variable {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
  (e : ∀ p : Geometric X, ((Scheme.pointSmallEtale p.s).sheafFiber.obj F : AddCommGrpCat) ≃+
    A p)

private lemma values_map (f : V ⟶ U) (b : F.obj.obj (op U)) :
    values e V (F.obj.map f.op b) = restrict f (values e U b) := by
  funext p t
  exact congrArg (e p) ((Scheme.pointSmallEtale p.s).toPresheafFiber_w_apply f t F.obj b)

private abbrev Lifted (U : X.Etale) :=
  Σ p : Geometric X, (Scheme.pointSmallEtale p.s).fiber.obj U

/-- A family of pointed neighbourhoods, one for each geometric lift, covers the test. -/
private lemma sheafFor_lifts (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {D : Lifted U → X.Etale} (f : ∀ i, D i ⟶ U)
    (z : ∀ i, (Scheme.pointSmallEtale i.1.s).fiber.obj (D i))
    (hz : ∀ i, (Scheme.pointSmallEtale i.1.s).fiber.map (f i) (z i) = i.2) :
    Presieve.IsSheafFor (F.obj ⋙ forget AddCommGrpCat) (Presieve.ofArrows D f) := by
  rw [Presieve.isSheafFor_iff_generate]
  apply (isSheaf_iff_isSheaf_of_type _ _).mp
    (((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj F).property)
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
  ext x
  refine iff_of_true (Set.mem_iUnion.mpr ?_) (Set.mem_univ x)
  let K := AlgebraicClosure (U.left.residueField x)
  let l : Spec (CommRingCat.of K) ⟶ U.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField x) K)) ≫
      U.left.fromSpecResidueField x
  let p : Geometric X := { K := K, s := l ≫ U.hom }
  let i : Lifted U := ⟨p, Over.homMk l rfl⟩
  have h : (z i).left ≫ (f i).left = l := congrArg (fun t => t.left) (hz i)
  refine ⟨i, (z i).left (IsLocalRing.closedPoint K), ?_⟩
  exact (congrArg (fun g : Spec (CommRingCat.of K) ⟶ U.left =>
    g (IsLocalRing.closedPoint K)) h).trans (U.left.fromSpecResidueField_apply x _)

private lemma values_injective (U : X.Etale) : Function.Injective (values e U) := by
  intro b c h
  have he (i : Lifted U) := (e i.1).injective (congrFun (congrFun h i.1) i.2)
  choose D f z hz hb using fun i : Lifted U =>
    ((Scheme.pointSmallEtale i.1.s).toPresheafFiber_eq_iff' (P := F.obj) U i.2 b c).mp (he i)
  apply (sheafFor_lifts F f z hz).isSeparatedFor.ext
  rintro Y g ⟨i⟩
  exact hb i

/-- Local sections with the prescribed values agree on overlaps, hence glue. -/
private lemma glue_values (a : Values A U)
    (ha : a ∈ locally (fun V => Set.range (values e V)) U) :
    a ∈ Set.range (values e U) := by
  choose D f z hz hb using fun i : Lifted U => ha i.1 i.2
  choose b hb using fun i => Set.mem_range.mp (hb i)
  have hc : Presieve.Arrows.Compatible (F.obj ⋙ forget AddCommGrpCat) f b := by
    intro i j Y g k hgk
    change F.obj.map g.op (b i) = F.obj.map k.op (b j)
    apply values_injective e
    rw [values_map, values_map, hb i, hb j, restrict_comp, restrict_comp, hgk]
  obtain ⟨c, hc, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp (sheafFor_lifts F f z hz) b hc
  refine ⟨c, ?_⟩
  funext p t
  let i : Lifted U := ⟨p, t⟩
  have hi : F.obj.map (f i).op c = b i := hc i
  have h : restrict (f i) (values e U c) = restrict (f i) a := by
    rw [← values_map, hi, hb i]
  have h' := congrFun (congrFun h i.1) (z i)
  unfold restrict at h'
  rw [hz i] at h'
  exact h'

end Sections

section Labels

variable (N : X → AddSubgroup M)

/-- The image of a constant representative in the quotient sheaf. -/
private def projected (U : X.Etale) : AddCommGrpCat.of M ⟶ (sheaf N).obj.obj (op U) :=
  (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M))).app (op U) ≫
    (projection N).hom.app (op U)

private lemma projected_map (f : V ⟶ U) :
    projected N U ≫ (sheaf N).obj.map f.op = projected N V := by
  let π := toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M)) ≫ (projection N).hom
  exact (π.naturality f.op).symm.trans (Category.id_comp _)

private lemma germ_eq_base (p : Geometric X) (t : (Scheme.pointSmallEtale p.s).fiber.obj U) :
    germ (projection N) p.s U t = germ (projection N) p.s (Scheme.Etale.mk (𝟙 X))
      (Over.homMk p.s (Category.comp_id p.s)) := by
  let B := Scheme.Etale.mk (𝟙 X)
  let f : U ⟶ B := MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom)
  let z : (Scheme.pointSmallEtale p.s).fiber.obj B := Over.homMk p.s (Category.comp_id p.s)
  have hz : (Scheme.pointSmallEtale p.s).fiber.map f t = z :=
    Over.OverMorphism.ext (Over.w t)
  change projected N U ≫ (Scheme.pointSmallEtale p.s).toPresheafFiber U t (sheaf N).obj =
    projected N B ≫ (Scheme.pointSmallEtale p.s).toPresheafFiber B z (sheaf N).obj
  rw [← projected_map N f, Category.assoc,
    GrothendieckTopology.Point.toPresheafFiber_w, hz]

private lemma equiv_of_ker {B : Type u} [AddCommGroup B] {C : Type v} [AddCommGroup C]
    (f : M →+ B) (g : M →+ C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) : ∃ e : B ≃+ C, ∀ m, e (f m) = g m := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let d := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  refine ⟨e.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq h).trans d), fun m => ?_⟩
  change d (QuotientAddGroup.quotientAddEquivOfEq h (e.symm (e (QuotientAddGroup.mk m)))) = _
  rw [e.symm_apply_apply]
  rfl

variable {N} {q : ∀ p, M →+ A p}

/-- Compare presentations over the identity test, then transport to every lift. -/
private lemma stalk_equiv (hN : OpenRelations N)
    (hq : ∀ p, Function.Surjective (q p) ∧ (q p).ker = N (p.s (IsLocalRing.closedPoint p.K)))
    (p : Geometric X) :
    ∃ e : ((Scheme.pointSmallEtale p.s).sheafFiber.obj (sheaf N) : AddCommGrpCat) ≃+ A p,
      ∀ (U : X.Etale) (t : (Scheme.pointSmallEtale p.s).fiber.obj U) (m : M),
        e (germ (projection N) p.s U t m) = q p m := by
  let B := Scheme.Etale.mk (𝟙 X)
  let z : (Scheme.pointSmallEtale p.s).fiber.obj B := Over.homMk p.s (Category.comp_id p.s)
  obtain ⟨hs, hk⟩ := (etaleRelationQuotient X M N hN).2.1 p.K p.s B z
  obtain ⟨e, he⟩ := equiv_of_ker (germ (projection N) p.s B z).hom (q p)
    hs (hq p).1 (hk.trans (hq p).2.symm)
  refine ⟨e, fun U t m => ?_⟩
  rw [germ_eq_base N p t]
  exact he m

end Labels

section Locality

variable {R S : ∀ U : X.Etale, Set (Values A U)} {q : ∀ p, M →+ A p}

/-- The condition in `locally` at a single geometric lift. -/
private def Near (S : ∀ U : X.Etale, Set (Values A U)) (a : Values A U)
    (p : Geometric X) (t : (Scheme.pointSmallEtale p.s).fiber.obj U) : Prop :=
  ∃ (V : X.Etale) (f : V ⟶ U) (z : (Scheme.pointSmallEtale p.s).fiber.obj V),
    (Scheme.pointSmallEtale p.s).fiber.map f z = t ∧ restrict f a ∈ S V

private lemma near_of_restrict {a : Values A U} {p : Geometric X}
    {t : (Scheme.pointSmallEtale p.s).fiber.obj U} (f : V ⟶ U)
    (z : (Scheme.pointSmallEtale p.s).fiber.obj V)
    (hz : (Scheme.pointSmallEtale p.s).fiber.map f z = t)
    (h : Near S (restrict f a) p z) : Near S a p t := by
  obtain ⟨W, g, w, hw, hg⟩ := h
  refine ⟨W, g ≫ f, w, ?_, ?_⟩
  · rw [Functor.map_comp]
    exact (congrArg ((Scheme.pointSmallEtale p.s).fiber.map f) hw).trans hz
  · rwa [← restrict_comp]

/-- Shrink to the open where the two families agree. -/
private lemma near_of_equal (ho : OpenEquality R) {a b : Values A U}
    (ha : a ∈ R U) (hb : b ∈ R U) {p : Geometric X}
    {t : (Scheme.pointSmallEtale p.s).fiber.obj U} (h : a p t = b p t)
    (hs : ∀ (V : X.Etale) (f : V ⟶ U), restrict f b ∈ S V) : Near S a p t := by
  obtain ⟨O, hO⟩ := ho U a b ha hb
  let l : Spec (CommRingCat.of p.K) ⟶ U.left := t.left
  have ht : Set.range l ⊆ Set.range O.ι := by
    rw [O.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint p.K)]
    exact (hO p t).mp h
  let V := Scheme.Etale.mk (O.ι ≫ U.hom)
  let f : V ⟶ U := MorphismProperty.Over.homMk O.ι rfl
  let y := IsOpenImmersion.lift O.ι l ht
  have hl : y ≫ O.ι = l := IsOpenImmersion.lift_fac O.ι l ht
  let z : (Scheme.pointSmallEtale p.s).fiber.obj V :=
    Over.homMk y
      ((Category.assoc _ _ U.hom).symm.trans ((congrArg (· ≫ U.hom) hl).trans (Over.w t)))
  refine ⟨V, f, z, Over.OverMorphism.ext hl, ?_⟩
  have he : restrict f a = restrict f b := by
    funext r w
    apply (hO r ((Scheme.pointSmallEtale r.s).fiber.map f w)).mpr
    exact (w.left (IsLocalRing.closedPoint r.K) : O).property
  rw [he]
  exact hs V f

/-- At a given lift, choose a label there and realize it on a pointed neighbourhood. -/
private lemma family_near (hr : Stable R) (ho : OpenEquality R)
    (hq : ∀ p, Function.Surjective (q p))
    (hl : ∀ U m, label q U m ∈ locally R U) (hs : ∀ U m, label q U m ∈ S U)
    {a : Values A U} (ha : a ∈ R U) (p : Geometric X)
    (t : (Scheme.pointSmallEtale p.s).fiber.obj U) : Near S a p t := by
  obtain ⟨m, hm⟩ := hq p (a p t)
  obtain ⟨V, f, z, hz, hb⟩ := hl U m p t
  apply near_of_restrict f z hz
  apply near_of_equal ho (hr f ha) hb
  · change a p ((Scheme.pointSmallEtale p.s).fiber.map f z) = q p m
    rw [hz, hm]
  · exact fun W _ => hs W m

/-- At each lift a section has the same germ as a projected label. -/
private lemma section_locally {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (e : ∀ p : Geometric X, ((Scheme.pointSmallEtale p.s).sheafFiber.obj F : AddCommGrpCat) ≃+
      A p) (hq : ∀ p, Function.Surjective (q p))
    (hl : ∀ U m, label q U m ∈ locally R U)
    (hs : ∀ U m, label q U m ∈ Set.range (values e U))
    (b : F.obj.obj (op U)) : values e U b ∈ locally R U := by
  intro p t
  obtain ⟨m, hm⟩ := hq p (values e U b p t)
  obtain ⟨c, hc⟩ := hs U m
  have he : values e U b p t = values e U c p t := by rw [hc]; exact hm.symm
  obtain ⟨V, f, z, hz, hbc⟩ :=
    ((Scheme.pointSmallEtale p.s).toPresheafFiber_eq_iff' (P := F.obj) U t b c).mp
      ((e p).injective he)
  apply near_of_restrict f z hz
  rw [← values_map, hbc, values_map, hc]
  exact hl V m p z

end Locality

end EtaleFamilyComponents

/-- The quotient represents exactly the assignments locally obtained from families. -/
theorem etaleFamilyComponents : EtaleFamilyComponentsStatement.{u, v} := by
  intro X A R hr ho M _ q N hN hq hl
  choose e he using stalk_equiv hN hq
  have hs (U : X.Etale) (m : M) : label q U m ∈ Set.range (values e U) := by
    refine ⟨projected N U m, ?_⟩
    funext p t
    exact he p U t m
  have hsurj := fun p => (hq p).1
  refine ⟨e, he, fun U => ⟨values_injective e U, Set.Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨b, rfl⟩
    exact section_locally e hsurj hl hs b
  · intro a ha
    apply glue_values e
    intro p t
    obtain ⟨V, f, z, hz, hb⟩ := ha p t
    exact near_of_restrict f z hz (family_near hr ho hsurj hl hs hb p z)

end Langlands.AlgebraicGeometry
