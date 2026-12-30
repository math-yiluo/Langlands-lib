import Langlands.AlgebraicGeometry.IndSchemePresentation.Reduction
import Langlands.AlgebraicGeometry.IndSchemePresentation.BoundedNeighborhoodsProof
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.Functor.OfSequence
import Langlands.AlgebraicGeometry.IndSchemeTopologyProof

/-! # Representing the reduction by gluing stable opens -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.ReducedSubscheme

namespace Langlands.IndSchemePresentation
namespace Reduction

variable {S : Scheme.{u}} {X Y Z : Over S}

private theorem liftImmersion (i : X ⟶ Y) [IsImmersion i.left]
    (p : Z ⟶ Y) [IsReduced Z.left] (h : Set.range p.left ⊆ Set.range i.left) :
    ∃ q : Z ⟶ X, q ≫ i = p := by
  let W := Over.mk (i.left.coborderRange.ι ≫ Y.hom)
  let a : X ⟶ W := Over.homMk i.left.liftCoborder (by
    change i.left.liftCoborder ≫ i.left.coborderRange.ι ≫ Y.hom = _
    rw [← Category.assoc, Scheme.Hom.liftCoborder_ι, Over.w])
  have : IsClosedImmersion a.left := inferInstanceAs (IsClosedImmersion i.left.liftCoborder)
  have hp : Set.range p.left ⊆ Set.range i.left.coborderRange.ι := by
    rintro y hy
    obtain ⟨x, rfl⟩ := h hy
    exact ⟨i.left.liftCoborder x, by rw [← Scheme.Hom.comp_apply, Scheme.Hom.liftCoborder_ι]⟩
  let b : Z ⟶ W := Over.homMk (IsOpenImmersion.lift _ _ hp) (by
    change _ ≫ i.left.coborderRange.ι ≫ Y.hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  have hb : b.left ≫ i.left.coborderRange.ι = p.left := IsOpenImmersion.lift_fac _ _ hp
  have ha : a.left ≫ i.left.coborderRange.ι = i.left := Scheme.Hom.liftCoborder_ι _
  have hr : Set.range b.left ⊆ Set.range a.left := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := h ⟨z, rfl⟩
    refine ⟨x, i.left.coborderRange.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha, hb, hx]
  obtain ⟨q, hq⟩ := BoundedNeighborhoods.lift_closed a b hr
  refine ⟨q, Over.OverMorphism.ext ?_⟩
  rw [Over.comp_left, ← ha, ← Category.assoc, ← Over.comp_left, hq, hb]

private theorem openImmersion (i : X ⟶ Y) [IsImmersion i.left] [IsReduced Y.left]
    (h : IsOpen (Set.range i.left)) : IsOpenImmersion i.left := by
  let U : Y.left.Opens := ⟨_, h⟩
  let W := Over.mk (U.ι ≫ Y.hom)
  let p : W ⟶ Y := Over.homMk U.ι
  have : IsReduced W.left := inferInstanceAs (IsReduced U.toScheme)
  have hp : Set.range p.left = Set.range i.left := U.range_ι
  obtain ⟨q, hq⟩ := liftImmersion i p hp.subset
  have he : q.left ≫ i.left = U.ι := congrArg CommaMorphism.left hq
  let r := IsOpenImmersion.lift U.ι i.left hp.symm.subset
  have hr : r ≫ U.ι = i.left := IsOpenImmersion.lift_fac _ _ _
  have : IsIso r := ⟨q.left, by rw [← cancel_mono i.left, Category.assoc, he, hr, Category.id_comp],
    by rw [← cancel_mono U.ι, Category.assoc, hr, he, Category.id_comp]⟩
  rw [← hr]
  infer_instance

private theorem existsChart (Y : Over S) (U : Y.left.Opens) :
    ∃ (X : Over S) (i : X ⟶ Y), IsReduced X.left ∧ IsImmersion i.left ∧
      Set.range i.left = U := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds U.toScheme)
  let f := I.subschemeι ≫ U.ι
  refine ⟨Over.mk (f ≫ Y.hom), Over.homMk f rfl, isReduced_vanishingIdeal_subscheme _,
    inferInstanceAs (IsImmersion (I.subschemeι ≫ U.ι)), ?_⟩
  have h : Set.range I.subschemeι = Set.univ := range_subschemeι_vanishingIdeal _
  change Set.range (U.ι ∘ I.subschemeι) = _
  rw [Set.range_comp, h, Set.image_univ, Scheme.Opens.range_ι]

variable {K : Type u} [Field K] [IsAlgClosed K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

private theorem subset_of_points (ft : P.FiniteType) (n : ℕ)
    {U V : Set (P.X n).left} (hU : IsOpen U) (hV : IsLocallyClosed Vᶜ)
    (h : ∀ x, P.stageValue n x ∈ U → P.stageValue n x ∈ V) : U ⊆ V := by
  have := (ft n).1
  have hj := LocallyOfFiniteType.jacobsonSpace (P.X n).hom
  intro a ha
  by_contra hv
  obtain ⟨z, hz, hc⟩ := jacobsonSpace_iff_locallyClosed.mp hj (U ∩ Vᶜ)
    ⟨a, ha, hv⟩ (hU.isLocallyClosed.inter hV)
  change IsClosed {z} at hc
  have hg : ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))).hom =
      𝟙 (Spec (CommRingCat.of K)) := by
    rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let x : P.StagePoints n := Over.homMk (pointOfClosedPoint (P.X n).hom z hc)
    ((pointOfClosedPoint_comp _ _ _).trans hg.symm)
  have hx : P.stageValue n x = z := pointOfClosedPoint_apply _ _ _ _
  exact hz.2 (hx ▸ h x (hx.symm ▸ hz.1))

private structure Charts where
  V : ℕ → Over (Spec (CommRingCat.of K))
  a (n : ℕ) : V n ⟶ P.X n
  red (n : ℕ) : IsReduced (V n).left
  imm (n : ℕ) : IsImmersion (a n).left
  step (n : ℕ) : V n ⟶ V (n+1)
  opn (n : ℕ) : IsOpenImmersion (step n).left
  fac (n : ℕ) : step n ≫ a (n+1) = a n ≫ P.step n
  covers (n : ℕ) : ∃ (m : ℕ) (j : P.X n ⟶ P.X m),
    Set.range j.left ⊆ Set.range (a m).left ∧
    ∀ (A : CommAlgCat.{u} K) (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ P.X n),
      P.points m A (x ≫ j) = P.points n A x

omit [IsAlgClosed K] in
private theorem chartStep {V W : Over (Spec (CommRingCat.of K))} [IsReduced V.left]
    [IsReduced W.left] (n : ℕ) (a : V ⟶ P.X n) (b : W ⟶ P.X (n+1))
    [IsImmersion a.left] [IsImmersion b.left] (U : (P.X (n+1)).left.Opens)
    (h : Set.range (a ≫ P.step n).left = U) (hb : (U : Set _) ⊆ Set.range b.left) :
    ∃ f : V ⟶ W, IsOpenImmersion f.left ∧ f ≫ b = a ≫ P.step n := by
  have := P.closed n
  obtain ⟨f, hf⟩ := liftImmersion b (a ≫ P.step n) (h.subset.trans hb)
  refine ⟨f, ?_, hf⟩
  have : IsImmersion (f.left ≫ b.left) := by
    rw [← Over.comp_left, hf, Over.comp_left]
    infer_instance
  have := IsImmersion.of_comp f.left b.left
  apply openImmersion f
  have hr : Set.range f.left = b.left ⁻¹' (U : Set _) := by
    rw [← h, ← hf, Over.comp_left]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, b.left.isEmbedding.injective hz⟩
  rw [hr]
  exact U.isOpen.preimage b.left.continuous

/-- Interiors on geometric points yield stage opens whose images remain open
and which eventually contain the image of every entire stage. -/
theorem stableOpens (ft : P.FiniteType) (bd : P.HasBoundedNeighborhoods) :
    ∃ U : ∀ n, (P.X n).left.Opens,
    (∀ n, IsOpen ((P.step n).left '' (U n : Set _)) ∧
      (P.step n).left '' (U n : Set _) ⊆ (U (n+1) : Set _)) ∧
    ∀ n, ∃ m, n ≤ m ∧ ∀ j : P.X n ⟶ P.X m,
      (∀ (A : CommAlgCat.{u} K) (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ P.X n),
        P.points m A (x ≫ j) = P.points n A x) → Set.range j.left ⊆ (U m : Set _) := by
  let _ := P.geometricTopology
  have ho (n m : ℕ) : ∃ U : (P.X m).left.Opens, ∀ x : P.StagePoints m,
      P.stageValue m x ∈ U ↔ P.points m (CommAlgCat.of K K) x ∈ interior (P.stageRange n) := by
    obtain ⟨U, hu, e⟩ := ((geometricTopology_spec P).1 (interior (P.stageRange n))).mp
      isOpen_interior m
    exact ⟨⟨U, hu⟩, fun x => Set.ext_iff.mp e x⟩
  choose U hU using ho
  refine ⟨fun n => U n n, ?_, ?_⟩
  · intro n
    have := P.closed n
    have h : (P.step n).left '' (U n n : Set _) = (U n (n+1) : Set _) := by
      have sub : (U n (n+1) : Set _) ⊆ Set.range (P.step n).left := by
        apply subset_of_points P ft _ (U n (n+1)).isOpen
          (P.step n).left.isClosedMap.isClosed_range.isOpen_compl.isLocallyClosed
        intro x hx
        obtain ⟨p, hp⟩ := interior_subset ((hU n (n+1) x).mp hx)
        have e := P.injective (n+1) _ ((P.compatible n _ p).trans hp)
        rw [← e]
        exact ⟨P.stageValue n p, rfl⟩
      have e : (U n n : Set _) = (P.step n).left ⁻¹' (U n (n+1) : Set _) := by
        have he (x : P.StagePoints n) : P.stageValue n x ∈ U n n ↔
            P.stageValue n x ∈ (P.step n).left ⁻¹' (U n (n+1) : Set _) := by
          change _ ↔ P.stageValue (n+1) (x ≫ P.step n) ∈ U n (n+1)
          rw [hU, hU, P.compatible]
        have hp := (U n (n+1)).isOpen.preimage (P.step n).left.continuous
        exact Set.Subset.antisymm
          (subset_of_points P ft _ (U n n).isOpen hp.isClosed_compl.isLocallyClosed
            fun x => (he x).mp)
          (subset_of_points P ft _ hp (U n n).isOpen.isClosed_compl.isLocallyClosed
            fun x => (he x).mpr)
      rw [e, Set.image_preimage_eq_of_subset sub]
    rw [h]
    refine ⟨(U n (n+1)).isOpen, ?_⟩
    apply subset_of_points P ft _ (U n (n+1)).isOpen
      (U (n+1) (n+1)).isOpen.isClosed_compl.isLocallyClosed
    intro x hx
    exact (hU _ _ x).mpr (interior_mono (P.stageRange_mono (Nat.le_succ n))
      ((hU n (n+1) x).mp hx))
  intro n
  obtain ⟨T, m, hT, hn, hm⟩ := bd n
  refine ⟨max n m, le_max_left n m, ?_⟩
  intro j hj
  rw [Set.range_subset_iff]
  have hp : Set.univ ⊆ j.left ⁻¹' (U (max n m) (max n m) : Set _) := by
    apply subset_of_points P ft n isOpen_univ
      ((U _ _).isOpen.preimage j.left.continuous).isClosed_compl.isLocallyClosed
    intro x _
    apply (hU _ _ (x ≫ j)).mpr
    rw [hj]
    exact interior_maximal (hm.trans (P.stageRange_mono (le_max_right n m))) hT (hn ⟨x, rfl⟩)
  exact fun y => hp (Set.mem_univ y)

private theorem sequenceOpen {V : ℕ → Scheme.{u}} (f : ∀ i, V i ⟶ V (i+1))
    (hf : ∀ i, IsOpenImmersion (f i)) {i j : ℕ} (g : i ⟶ j) :
    IsOpenImmersion ((Functor.ofSequence f).map g) := by
  have h := leOfHom g
  rw [Subsingleton.elim g (homOfLE h)]
  clear g
  induction h with
  | refl =>
    change IsOpenImmersion ((Functor.ofSequence f).map (𝟙 i))
    rw [(Functor.ofSequence f).map_id]
    infer_instance
  | @step j h ih =>
    rw [← homOfLE_comp h (Nat.le_add_right j 1), Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ]
    exact @IsOpenImmersion.comp (V i) (V j) (V (j+1))
      ((Functor.ofSequence f).map (homOfLE h)) (f j) ih (hf j)

section Glue

variable (D : ℕ ⥤ Scheme.{u}) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (D.map f)]

private theorem locallyDirected : (D ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k fi fj x y h
  change D.map fi x = D.map fj y at h
  rcases le_total i j with hij | hji
  · refine ⟨i, 𝟙 _, homOfLE hij, x, ?_, ?_⟩
    · change D.map (𝟙 i) x = x
      rw [D.map_id]
      rfl
    · apply (D.map fj).isOpenEmbedding.injective
      change D.map fj (D.map (homOfLE hij) x) = _
      rw [← Scheme.Hom.comp_apply, ← D.map_comp, Subsingleton.elim (homOfLE hij ≫ fj) fi, h]
  · refine ⟨j, homOfLE hji, 𝟙 _, y, ?_, ?_⟩
    · apply (D.map fi).isOpenEmbedding.injective
      change D.map fi (D.map (homOfLE hji) y) = _
      rw [← Scheme.Hom.comp_apply, ← D.map_comp, Subsingleton.elim (homOfLE hji ≫ fi) fj, h]
    · change D.map (𝟙 j) y = y
      rw [D.map_id]
      rfl

variable [(D ⋙ Scheme.forget).IsLocallyDirected]

private theorem compactFactor {T : Scheme.{u}} [CompactSpace T] (p : T ⟶ colimit D) :
    ∃ (i : ℕ) (q : T ⟶ D.obj i), q ≫ colimit.ι D i = p := by
  have hm : Monotone (fun i => Set.range (colimit.ι D i)) := by
    intro i j h
    rintro _ ⟨x, rfl⟩
    exact ⟨D.map (homOfLE h) x, by rw [← Scheme.Hom.comp_apply, colimit.w]⟩
  have hc : Set.range p ⊆ ⋃ i, Set.range (colimit.ι D i) := by
    intro x _
    exact Set.mem_iUnion.mpr (Scheme.IsLocallyDirected.ι_jointly_surjective D x)
  obtain ⟨i, hi⟩ := (isCompact_range p.continuous).elim_directed_cover _
    (fun i => (colimit.ι D i).isOpenEmbedding.isOpen_range) hc hm.directed_le
  exact ⟨i, IsOpenImmersion.lift _ _ hi, IsOpenImmersion.lift_fac _ _ hi⟩

end Glue

private structure Glued (V : ℕ → Over S) (f : ∀ i, V i ⟶ V (i+1)) where
  Y : Over S
  red : IsReduced Y.left
  ft : LocallyOfFiniteType Y.hom
  ι (i : ℕ) : V i ⟶ Y
  opn (i : ℕ) : IsOpenImmersion (ι i).left
  fac (i : ℕ) : f i ≫ ι (i+1) = ι i
  lift (T : Over S) [CompactSpace T.left] (p : T ⟶ Y) :
    ∃ (i : ℕ) (q : T ⟶ V i), q ≫ ι i = p

private theorem glue (V : ℕ → Over S) (f : ∀ i, V i ⟶ V (i+1))
    (hf : ∀ i, IsOpenImmersion (f i).left) (hr : ∀ i, IsReduced (V i).left)
    (ht : ∀ i, LocallyOfFiniteType (V i).hom) : Nonempty (Glued V f) := by
  let D : ℕ ⥤ Scheme.{u} := Functor.ofSequence (X := fun i => (V i).left) (fun i => (f i).left)
  have ho : ∀ {i j} (g : i ⟶ j), IsOpenImmersion (D.map g) :=
    fun {_ _} g => sequenceOpen (V := fun i => (V i).left) (fun i => (f i).left) hf g
  have := locallyDirected D
  let c : Cocone D := ⟨S, NatTrans.ofSequence (fun i => (V i).hom) (by
    intro i
    dsimp only [D, Functor.const_obj_map]
    rw [Functor.ofSequence_map_homOfLE_succ]
    change (f i).left ≫ (V (i+1)).hom = (V i).hom ≫ 𝟙 S
    rw [Category.comp_id, Over.w])⟩
  let Y : Over S := Over.mk (colimit.desc D c)
  let ι : ∀ i, V i ⟶ Y := fun i => Over.homMk (colimit.ι D i) (colimit.ι_desc c i)
  refine ⟨⟨Y, ?_, ?_, ι, fun i => ?_, ?_, ?_⟩⟩
  · exact (IsReduced.iff_of_openCover _ (Scheme.IsLocallyDirected.openCover D)).mpr hr
  · change LocallyOfFiniteType (colimit.desc D c)
    have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FiniteType)
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{u})
      (Scheme.IsLocallyDirected.openCover D)]
    intro i
    change LocallyOfFiniteType ((ι i).left ≫ Y.hom)
    rw [Over.w]
    exact ht i
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι D i))
  · intro i
    apply Over.OverMorphism.ext
    have h := colimit.w D (homOfLE (Nat.le_add_right i 1))
    unfold D at h
    rw [Functor.ofSequence_map_homOfLE_succ] at h
    exact h
  · intro T _ p
    obtain ⟨i, q, hq⟩ := compactFactor D p.left
    refine ⟨i, Over.homMk q ?_, Over.OverMorphism.ext hq⟩
    change T.left ⟶ (V i).left at q
    rw [← Over.w (ι i), ← Category.assoc, show q ≫ (ι i).left = p.left from hq, Over.w]

section Tests

omit [IsAlgClosed K]
variable {P} (C : Charts P) (G : Glued C.V C.step)
  {A : CommAlgCat.{u} K}

private theorem promote {i j : ℕ} (h : i ≤ j)
    (p : (algSpec (CommRingCat.of K)).obj (op A) ⟶ C.V i) :
    ∃ q : (algSpec (CommRingCat.of K)).obj (op A) ⟶ C.V j,
      q ≫ G.ι j = p ≫ G.ι i ∧ P.points j A (q ≫ C.a j) = P.points i A (p ≫ C.a i) := by
  induction h with
  | refl => exact ⟨p, rfl, rfl⟩
  | @step j h ih =>
    obtain ⟨q, e, e'⟩ := ih
    refine ⟨q ≫ C.step j, ?_, ?_⟩
    · rw [Category.assoc, G.fac, e]
    · rw [Category.assoc, C.fac, ← Category.assoc, P.compatible, e']

private theorem consistent (i j : ℕ)
    (p : (algSpec (CommRingCat.of K)).obj (op A) ⟶ C.V i)
    (q : (algSpec (CommRingCat.of K)).obj (op A) ⟶ C.V j) :
    p ≫ G.ι i = q ≫ G.ι j ↔ P.points i A (p ≫ C.a i) = P.points j A (q ≫ C.a j) := by
  obtain ⟨r, e, er⟩ := promote C G (le_max_left i j) p
  obtain ⟨s, d, ds⟩ := promote C G (le_max_right i j) q
  rw [← e, ← d, ← er, ← ds, (P.injective _ _).eq_iff]
  have := C.imm (max i j)
  have := G.opn (max i j)
  constructor
  · intro h
    have eq : r = s := Over.OverMorphism.ext ((cancel_mono (G.ι (max i j)).left).mp
      (congrArg CommaMorphism.left h))
    rw [eq]
  · intro h
    have eq : r = s := Over.OverMorphism.ext ((cancel_mono (C.a (max i j)).left).mp
      (congrArg CommaMorphism.left h))
    rw [eq]

include C G in
private theorem represent : Nonempty P.Reduction := by
  have hl (A : CommAlgCat.{u} K) (p : (algSpec (CommRingCat.of K)).obj (op A) ⟶ G.Y) :
      ∃ i, ∃ q : (algSpec (CommRingCat.of K)).obj (op A) ⟶ C.V i, q ≫ G.ι i = p := by
    have : CompactSpace ((algSpec (CommRingCat.of K)).obj (op A)).left :=
      inferInstanceAs (CompactSpace (Spec (CommRingCat.of A)))
    exact G.lift _ p
  choose i q hq using hl
  let pts := fun A p => P.points (i A p) A (q A p ≫ C.a (i A p))
  have hp (A : CommAlgCat.{u} K) (n : ℕ)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ C.V n) :
      pts A (x ≫ G.ι n) = P.points n A (x ≫ C.a n) :=
    (consistent C G _ _ _ x).mp (hq A _)
  refine ⟨⟨G.Y, G.red, G.ft, pts, ?_, ?_, ?_⟩⟩
  · intro A p r h
    exact (hq A p).symm.trans (((consistent C G _ _ (q A p) (q A r)).mpr h).trans (hq A r))
  · intro A B f p
    conv_rhs => rw [← hq A p, ← Category.assoc, hp, Category.assoc]
    exact P.natural _ _ _
  · intro A x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨i A p, C.V (i A p), C.red _, q A p, C.a _, rfl⟩
    · rintro ⟨n, Z, hz, a, b, rfl⟩
      obtain ⟨m, j, hr, hj⟩ := C.covers n
      have := C.imm m
      have sub : Set.range (b ≫ j).left ⊆ Set.range (C.a m).left := by
        rintro _ ⟨z, rfl⟩
        exact hr ⟨b.left z, rfl⟩
      obtain ⟨t, ht⟩ := liftImmersion (C.a m) (b ≫ j) sub
      refine ⟨(a ≫ t) ≫ G.ι m, ?_⟩
      rw [hp, Category.assoc, ht, ← Category.assoc, hj]

end Tests

omit [IsAlgClosed K] in
/-- Glue the reductions of the stage opens over the ground field. -/
theorem ofStableOpens (ft : P.FiniteType) (U : ∀ n, (P.X n).left.Opens)
    (hu : ∀ n, IsOpen ((P.step n).left '' (U n : Set _)) ∧
      (P.step n).left '' (U n : Set _) ⊆ (U (n+1) : Set _))
    (hc : ∀ n, ∃ m, n ≤ m ∧ ∀ j : P.X n ⟶ P.X m,
      (∀ (A : CommAlgCat.{u} K) (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ P.X n),
        P.points m A (x ≫ j) = P.points n A x) → Set.range j.left ⊆ (U m : Set _)) :
    Nonempty P.Reduction := by
  choose V a red imm ra using fun n => existsChart (P.X n) (U n)
  have hs (n : ℕ) : ∃ f : V n ⟶ V (n+1), IsOpenImmersion f.left ∧
      f ≫ a (n+1) = a n ≫ P.step n := by
    have := red n
    have := red (n+1)
    have := imm n
    have := imm (n+1)
    apply chartStep P n (a n) (a (n+1)) ⟨_, (hu n).1⟩
    · change Set.range ((P.step n).left ∘ (a n).left) = _
      rw [Set.range_comp, ra]
      rfl
    · rw [ra]
      exact (hu n).2
  choose f opn fac using hs
  have hC : Nonempty (Charts P) := by
    refine ⟨⟨V, a, red, imm, f, opn, fac, ?_⟩⟩
    intro n
    obtain ⟨m, h, hm⟩ := hc n
    obtain ⟨j, _, hj⟩ := P.exists_stageInclusion h
    exact ⟨m, j, by rw [ra]; exact hm j hj, hj⟩
  obtain ⟨C⟩ := hC
  have hf (n : ℕ) : LocallyOfFiniteType (C.V n).hom := by
    have := C.imm n
    have := (ft n).1
    rw [← Over.w (C.a n)]
    infer_instance
  obtain ⟨G⟩ := Reduction.glue C.V C.step C.opn C.red hf
  exact Reduction.represent C G

end Reduction

/-- The stable interiors of the stages give an open exhaustion of the reduction. -/
theorem reduction : ReductionStatement.{u,v} := by
  intro K _ _ F P ft bd
  obtain ⟨U, hu, hc⟩ := Reduction.stableOpens P ft bd
  exact Reduction.ofStableOpens P ft U hu hc

end Langlands.IndSchemePresentation
