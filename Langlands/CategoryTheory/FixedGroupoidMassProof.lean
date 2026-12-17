import Langlands.CategoryTheory.FixedGroupoidMass
import Langlands.CategoryTheory.GroupoidPresentationProof

/-! # Counting fixed objects by lifting their structure maps -/

open CategoryTheory CategoryTheory.Endofunctor

namespace Langlands.GroupoidCardinality

universe u v u' v' w

namespace FixedMass

variable {C : Type u} [Category.{v} C] [IsGroupoid C]
  {D : Type u'} [Category.{v'} D] [IsGroupoid D]
  {π : C ⥤ D} {F : C ⥤ C} {G : D ⥤ D}

private lemma fixedIsGroupoid (F : C ⥤ C) : IsGroupoid (IsoAlgebra F) := by
  have := isGroupoid_of_reflects_iso (Algebra.forget F)
  constructor
  intro X Y f
  exact (ObjectProperty.isIso_hom_iff f).mp (by infer_instance)

private abbrev Lifts (π : C ⥤ D) {x y : C} (b : π.obj x ⟶ π.obj y) :=
  {t : x ⟶ y // π.map t = b}

/-- Postcomposition acts simply transitively on the lifts of any given arrow. -/
private noncomputable def liftsEquiv (π : C ⥤ D) [π.Full] {x y : C}
    (b : π.obj x ⟶ π.obj y) : Lifts π b ≃ InertiaKernel π y where
  toFun t := ⟨inv (π.preimage b) ≫ t.val, by
    rw [π.map_comp, t.property.trans (π.map_preimage b).symm, ← π.map_comp,
      IsIso.inv_hom_id, π.map_id]⟩
  invFun k := ⟨π.preimage b ≫ k.val, by
    rw [π.map_comp, π.map_preimage, k.property, Category.comp_id]⟩
  left_inv t := Subtype.ext (IsIso.hom_inv_id_assoc _ _)
  right_inv k := Subtype.ext (IsIso.inv_hom_id_assoc _ _)

/-- A chosen carrier and the image required of a lifted structure map. -/
private abbrev Block (π : C ⥤ D) (F : C ⥤ C) := Σ x, π.obj (F.obj x) ⟶ π.obj x

private noncomputable def lifted (B : Block π F) (t : Lifts π B.2) : IsoAlgebra F :=
  IsoAlgebra.mk B.1 (asIso t.val)

variable (e : π ⋙ G ≅ F ⋙ π)

private noncomputable def base (B : Block π F) : IsoAlgebra G :=
  IsoAlgebra.mk (π.obj B.1) (asIso (e.hom.app B.1 ≫ B.2))

private noncomputable def projected (B : Block π F) (t : Lifts π B.2) :
    (IsoAlgebra.mapOfNatIso e).obj (lifted B t) ⟶ base e B :=
  ObjectProperty.homMk
    { f := 𝟙 (π.obj B.1)
      h := by
        change G.map (𝟙 _) ≫ e.hom.app B.1 ≫ B.2 = (e.hom.app B.1 ≫ π.map t.val) ≫ 𝟙 _
        rw [G.map_id, Category.id_comp, Category.comp_id, t.property] }

omit [IsGroupoid C] in
private lemma exists_block [π.EssSurj] [IsGroupoid (IsoAlgebra G)] (s : Skeleton (IsoAlgebra G)) :
    ∃ B : Block π F, toSkeleton (base e B) = s := by
  let Y := (fromSkeleton (IsoAlgebra G)).obj s
  let x := π.objPreimage Y.carrier
  let i : π.obj x ≅ Y.carrier := π.objObjPreimageIso Y.carrier
  let b : π.obj (F.obj x) ⟶ π.obj x := e.inv.app x ≫ G.map i.hom ≫ Y.obj.str ≫ i.inv
  let f : base e ⟨x, b⟩ ⟶ Y := ObjectProperty.homMk
    { f := i.hom
      h := by
        change G.map i.hom ≫ Y.obj.str = (e.hom.app x ≫ b) ≫ i.hom
        simp [b] }
  exact ⟨⟨x, b⟩, toSkeleton_eq_iff.mpr ⟨asIso f⟩⟩

variable (A : IsoAlgebra F) (B : Block π F)

/-- Naturality converts the square downstairs into the prescribed image of the
structure obtained by transporting `A` along `u`. -/
private lemma transport (f : (IsoAlgebra.mapOfNatIso e).obj A ⟶ base e B)
    (u : A.carrier ⟶ B.1) (hu : π.map u = f.hom.f) :
    π.map (inv (F.map u) ≫ A.obj.str ≫ u) = B.2 := by
  have hf : G.map (π.map u) ≫ e.hom.app B.1 ≫ B.2 =
      (e.hom.app A.carrier ≫ π.map A.obj.str) ≫ π.map u := by
    rw [hu]
    exact f.hom.h
  have hn : G.map (π.map u) ≫ e.hom.app B.1 ≫ B.2 =
      e.hom.app A.carrier ≫ π.map (F.map u) ≫ B.2 := e.hom.naturality_assoc u B.2
  apply (cancel_epi (π.map (F.map u))).mp
  rw [← π.map_comp, IsIso.hom_inv_id_assoc, π.map_comp]
  apply (cancel_epi (e.hom.app A.carrier)).mp
  rw [← Category.assoc, ← hf, hn]

omit [IsGroupoid D] in
/-- The underlying arrow determines the target lift as well as the algebra arrow. -/
private lemma arrows_ext {a b : ArrowsTo (lifted B) A}
    (h : a.2.hom.f = b.2.hom.f) : a = b := by
  obtain ⟨t, f⟩ := a
  obtain ⟨s, g⟩ := b
  change f.hom.f = g.hom.f at h
  have hf : F.map f.hom.f ≫ t.val = A.obj.str ≫ f.hom.f := f.hom.h
  rw [h] at hf
  have ht : t = s := Subtype.ext ((cancel_epi (F.map g.hom.f)).mp (hf.trans g.hom.h.symm))
  subst s
  exact congrArg (Sigma.mk t) (ObjectProperty.hom_ext _ (Algebra.Hom.ext h))

private lemma pair_ext {α β : Type*} {p : α → β → Prop}
    {a b : Σ i, {x // p i x}} (h : a.1 = b.1) (h' : a.2.val = b.2.val) : a = b := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h')

/-- Arrows to all lifts in one block are lifts of arrows to its base. -/
private noncomputable def blockEquiv [π.Full] :
    ArrowsTo (lifted B) A ≃
      ((IsoAlgebra.mapOfNatIso e).obj A ⟶ base e B) × InertiaKernel π B.1 := by
  let T := fun f : (IsoAlgebra.mapOfNatIso e).obj A ⟶ base e B =>
    Lifts π (x := A.carrier) (y := B.1) f.hom.f
  refine Equiv.trans (β := Sigma T) ?_ (Equiv.sigmaEquivProdOfEquiv fun f =>
    liftsEquiv π (x := A.carrier) (y := B.1) f.hom.f)
  exact
    { toFun := fun a =>
        ⟨(IsoAlgebra.mapOfNatIso e).map a.2 ≫ projected e B a.1,
          ⟨a.2.hom.f, (Category.comp_id _).symm⟩⟩
      invFun := fun p =>
        ⟨⟨_, transport e A B p.1 p.2.val p.2.property⟩,
          ObjectProperty.homMk { f := p.2.val, h := IsIso.hom_inv_id_assoc _ _ }⟩
      left_inv := fun _ => arrows_ext A B rfl
      right_inv := fun p => by
        refine pair_ext (p := fun (f : (IsoAlgebra.mapOfNatIso e).obj A ⟶ base e B)
          (u : A.carrier ⟶ B.1) => π.map u = f.hom.f) ?_ rfl
        exact ObjectProperty.hom_ext _ (Algebra.Hom.ext ((Category.comp_id _).trans p.2.property)) }

variable (R : Skeleton (IsoAlgebra G) → Block π F)

private abbrev Index := Σ s, Lifts π (R s).2

private noncomputable def family (z : Index R) : IsoAlgebra F := lifted (R z.1) z.2

private noncomputable abbrev rep (s : Skeleton (IsoAlgebra G)) :=
  (fromSkeleton (IsoAlgebra G)).obj s

/-- An arrow can only land in the block of the projected source. Identify the
kernel factor for its underlying lift with the set of structures in that block. -/
private noncomputable def allEquiv [π.Full] [IsGroupoid (IsoAlgebra G)]
    (hR : ∀ s, toSkeleton (base e (R s)) = s) (s : Skeleton (IsoAlgebra G))
    (hs : toSkeleton ((IsoAlgebra.mapOfNatIso e).obj A) = s) :
    ArrowsTo (family R) A ≃ Lifts π (R s).2 × (rep s ⟶ rep s) := by
  let T := fun j => ArrowsTo (lifted (R j)) A
  have bij : Function.Bijective (Sigma.mk s : T s → Sigma T) := by
    refine ⟨sigma_mk_injective, ?_⟩
    rintro ⟨j, a⟩
    let f := (blockEquiv e A (R j) a).1
    have he : s = j := hs.symm.trans ((congr_toSkeleton_of_iso (asIso f)).trans (hR j))
    subst j
    exact ⟨a, rfl⟩
  let i := (toSkeleton_eq_iff.mp hs).some
  let j := (toSkeleton_eq_iff.mp (hR s)).some
  exact (Equiv.sigmaAssoc (fun k t => A ⟶ lifted (R k) t)).trans <|
    (Equiv.ofBijective _ bij).symm.trans <| (blockEquiv e A (R s)).trans <|
      (Equiv.prodComm _ _).trans <|
        Equiv.prodCongr (liftsEquiv π (R s).2).symm (i.homCongr j)

end FixedMass

open FixedMass

/-- A full equivariant projection with finite inertia kernels preserves the
weighted cardinality of fixed objects for every pulled-back weight. -/
theorem fixedGroupoidMass : FixedGroupoidMassStatement.{u, v, u', v', w} := by
  classical
  intro C _ _ D _ _ π _ _ hπ F G e h
  have := fixedIsGroupoid F
  have := h.groupoid
  have := h.classes
  let _ := Fintype.ofFinite (Skeleton (IsoAlgebra G))
  choose R hR using exists_block e
  have ft (s) : Finite (Lifts π (R s).2) :=
    Finite.of_equiv _ (liftsEquiv π (R s).2).symm
  let _ (s) := Fintype.ofFinite (Lifts π (R s).2)
  have cover (A : IsoAlgebra F) : ∃ z, Nonempty (A ≅ family R z) := by
    let s := toSkeleton ((IsoAlgebra.mapOfNatIso e).obj A)
    let t : Lifts π (R s).2 := ⟨_, π.map_preimage _⟩
    obtain ⟨z, f⟩ := (allEquiv e A R hR s rfl).symm (t, 𝟙 _)
    exact ⟨z, ⟨asIso f⟩⟩
  have hs (z : Index R) : toSkeleton ((IsoAlgebra.mapOfNatIso e).obj (family R z)) = z.1 :=
    (congr_toSkeleton_of_iso (asIso (projected e (R z.1) z.2))).trans (hR z.1)
  have fin (z : Index R) : Finite (ArrowsTo (family R) (family R z)) := by
    have := h.automorphisms (rep z.1)
    exact Finite.of_equiv _ (allEquiv e _ R hR z.1 (hs z)).symm
  obtain ⟨h', hsum⟩ := (presentation.{v, max u v, max u' v' v, w, 0}).1 _ _ (family R) cover fin
  refine ⟨h', ?_⟩
  intro K _ _ a
  rw [hsum, Fintype.sum_sigma]
  unfold weightedCard
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Nonempty (Lifts π (R s).2) := ⟨⟨_, π.map_preimage _⟩⟩
  have hn : (Nat.card (Lifts π (R s).2) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc
    _ = ∑ _t : Lifts π (R s).2, a.val (rep s) /
        ((Nat.card (Lifts π (R s).2) : K) * Nat.card (rep s ⟶ rep s)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      let z : Index R := ⟨s, t⟩
      rw [Nat.card_congr (allEquiv e _ R hR s (hs z)), Nat.card_prod, Nat.cast_mul]
      exact congrArg (fun x => x / _) (a.invariant (toSkeleton_eq_iff.mp (hs z)).some.hom)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        ← mul_div_assoc, mul_div_mul_left _ _ hn]

end Langlands.GroupoidCardinality
