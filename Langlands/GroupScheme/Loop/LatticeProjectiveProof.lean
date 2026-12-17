import Langlands.GroupScheme.Loop.LatticeProjective
import Langlands.GroupScheme.Loop.LatticeCriterionProof
import Langlands.RingTheory.Grassmannian.InvariantSummandProof
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

/-! # Bounded projective stages of the lattice functor -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.Grassmannian

universe u

namespace Langlands.GroupScheme.Loop
namespace Lattice

variable {k : Type u} [Field k] {r n : ℕ} {A B : CommAlgCat.{u} k}

abbrev Stage (r n : ℕ) (A : CommAlgCat.{u} k) := {L : Lattice r A // Bounded n L}

def Stage.map (f : A ⟶ B) (L : Stage r n A) : Stage r n B :=
  ⟨Lattice.map f.hom.toRingHom L.val, HasBounds.extend L.property f.hom.toRingHom⟩

def Stage.point (L : Stage r n A) : InvariantSummand.Point (shift r n k) A :=
  ⟨truncate n L.val.val, (latticeCriterion _ L.property).mp L.val.property, by
    rw [shift_map]
    exact truncate_stable L.property⟩

lemma Stage.point_bijective : Function.Bijective (point (r := r) (n := n) (A := A)) := by
  constructor
  · intro L M h
    apply Subtype.ext
    apply Subtype.ext
    apply (existsUnique_truncate _ (truncate_stable L.property)).unique ⟨L.property, rfl⟩
    exact ⟨M.property, congrArg Subtype.val h.symm⟩
  · rintro ⟨U, hp, h⟩
    rw [shift_map] at h
    obtain ⟨L, ⟨hb, he⟩, -⟩ := existsUnique_truncate U h
    have hL := (latticeCriterion L hb).mpr (by rw [he]; exact hp)
    exact ⟨⟨⟨L, hL⟩, hb⟩, Subtype.ext he⟩

def stageEquiv (r n : ℕ) (A : CommAlgCat.{u} k) :
    Stage r n A ≃ InvariantSummand.Point (shift r n k) A :=
  Equiv.ofBijective _ Stage.point_bijective

lemma stageEquiv_map (f : A ⟶ B) (L : Stage r n A) :
    stageEquiv r n B (Stage.map f L) =
      InvariantSummand.map (shift r n k) f (stageEquiv r n A L) :=
  Subtype.ext (truncate_extend f.hom.toRingHom L.property)

open Stacks.ProjectiveCohomology
attribute [local instance] MvPolynomial.gradedAlgebra

private lemma projective_of_embedding {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {m : ℕ} (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k))
    [IsClosedImmersion i] (h : i ≫ ProjSpace.π k m = p) : IsProjectiveMorphism p := by
  refine ⟨m, i ≫ (projModelIso k m).hom, inferInstance, ?_⟩
  rw [Category.assoc]
  exact (congrArg (i ≫ ·) (projModelIso_hom_structureMorphism k m)).trans h

open CategoryTheory.Limits

section Test

variable {R : CommRingCat.{u}} {X Y : Over (Spec R)}

abbrev TestHom (X : Over (Spec R)) (A : CommAlgCat.{u} R) :=
  (algSpec R).obj (op A) ⟶ X

private lemma test_ext {Z W : Scheme.{u}} (p : Z ⟶ Spec R) (a b : Z ⟶ W)
    (h : ∀ (A : CommAlgCat.{u} R) (g : TestHom (Over.mk p) A), g.left ≫ a = g.left ≫ b) :
    a = b := by
  refine Z.affineCover.hom_ext _ _ fun i => ?_
  let f := Z.affineCover.f i
  let U := Over.mk (f ≫ p)
  have hu : (algSpec R).essImage U := essImage_algSpec.mpr (inferInstanceAs (IsAffine (Spec _)))
  let e := hu.getIso
  apply (cancel_epi e.hom.left).mp
  rw [← Category.assoc, ← Category.assoc _ _ b]
  exact h hu.witness.unop (e.hom ≫ Over.homMk f rfl)

variable (F : ∀ A : CommAlgCat.{u} R, TestHom X A → TestHom Y A)
    (hn : ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : TestHom X A),
      F B ((algSpec R).map f.op ≫ x) = (algSpec R).map f.op ≫ F A x)

include hn in
private lemma lift_affine {U : Scheme.{u}} [IsAffine U] (x : U ⟶ X.left) :
    ∃ y : U ⟶ Y.left, y ≫ Y.hom = x ≫ X.hom ∧
      ∀ (A : CommAlgCat.{u} R) (g : ((algSpec R).obj (op A)).left ⟶ U)
        (a : TestHom X A), g ≫ x = a.left → g ≫ y = (F A a).left := by
  let T := Over.mk (x ≫ X.hom)
  let x' : T ⟶ X := Over.homMk x rfl
  have ht : (algSpec R).essImage T := essImage_algSpec.mpr (inferInstanceAs (IsAffine U))
  let e := ht.getIso
  let y : T ⟶ Y := e.inv ≫ F ht.witness.unop (e.hom ≫ x')
  refine ⟨y.left, Over.w y, ?_⟩
  intro A g a ha
  let b : (algSpec R).obj (op A) ⟶ T := Over.homMk g (by
    change g ≫ x ≫ X.hom = _
    rw [← Category.assoc, ha, Over.w])
  have hb : b ≫ x' = a := Over.OverMorphism.ext ha
  let f := algSpec.fullyFaithful.preimage (b ≫ e.inv)
  have H := hn f.unop (e.hom ≫ x')
  rw [Quiver.Hom.op_unop, show (algSpec R).map f = b ≫ e.inv from
    algSpec.fullyFaithful.map_preimage _, Category.assoc, Iso.inv_hom_id_assoc, hb,
    Category.assoc] at H
  exact congrArg (fun q : TestHom Y A => q.left) H.symm

include hn in
private lemma lift_tests :
    ∃ f : X ⟶ Y, ∀ (A : CommAlgCat.{u} R) (a : TestHom X A), a ≫ f = F A a := by
  let C := X.left.affineCover
  have (i : C.I₀) : IsAffine (C.X i) := inferInstanceAs (IsAffine (Spec _))
  choose y hy H using fun i => lift_affine F hn (C.f i)
  have compat (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ y i =
      pullback.snd (C.f i) (C.f j) ≫ y j := by
    let l := pullback.fst (C.f i) (C.f j)
    let r := pullback.snd (C.f i) (C.f j)
    refine test_ext (l ≫ C.f i ≫ X.hom) _ _ fun A g => ?_
    let a : TestHom X A := g ≫ Over.homMk (l ≫ C.f i) (by simp [Category.assoc])
    rw [← Category.assoc _ _ (y i), ← Category.assoc _ _ (y j)]
    refine (H i A _ a (by rw [Category.assoc]; rfl)).trans (H j A _ a ?_).symm
    rw [Category.assoc, ← pullback.condition]
    rfl
  let f : X ⟶ Y := Over.homMk (C.glueMorphisms y compat) (by
    refine C.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, C.ι_glueMorphisms, hy])
  have hf (i : C.I₀) : C.f i ≫ f.left = y i := C.ι_glueMorphisms y compat i
  refine ⟨f, fun A a => ?_⟩
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext (C.pullback₁ a.left) _ _ fun (i : C.I₀) => ?_
  let l := pullback.fst a.left (C.f i)
  let r := pullback.snd a.left (C.f i)
  refine test_ext (l ≫ ((algSpec R).obj (op A)).hom) _ _ fun B g => ?_
  let b : TestHom ((algSpec R).obj (op A)) B := g ≫ Over.homMk l rfl
  have hb : F B (b ≫ a) = b ≫ F A a := by
    have h := hn (algSpec.fullyFaithful.preimage b).unop a
    rwa [Quiver.Hom.op_unop, algSpec.fullyFaithful.map_preimage] at h
  change g.left ≫ l ≫ a.left ≫ f.left = g.left ≫ l ≫ (F A a).left
  have hla : l ≫ a.left = r ≫ C.f i := pullback.condition
  rw [← Category.assoc l, hla, Category.assoc r, hf i, ← Category.assoc _ r]
  have h : (g.left ≫ r) ≫ C.f i = (b ≫ a).left := by
    change _ = (g.left ≫ l) ≫ a.left
    rw [Category.assoc, Category.assoc, hla]
  rw [H i B _ _ h, hb]
  change (g.left ≫ l) ≫ _ = _
  rw [Category.assoc]

private lemma testHom_ext {f g : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} R) (a : TestHom X A), a ≫ f = a ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  refine test_ext X.hom _ _ fun A a => ?_
  exact congrArg (fun b : TestHom Y A => b.left) (h A (Over.homMk a.left (Over.w a)))

private lemma iso_tests (e : ∀ A : CommAlgCat.{u} R, TestHom X A ≃ TestHom Y A)
    (he : ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : TestHom X A),
      e B ((algSpec R).map f.op ≫ x) = (algSpec R).map f.op ≫ e A x) :
    ∃ i : X ≅ Y, ∀ (A : CommAlgCat.{u} R) (a : TestHom X A), a ≫ i.hom = e A a := by
  obtain ⟨f, hf⟩ := lift_tests (fun A => e A) he
  obtain ⟨g, hg⟩ := lift_tests (fun A => (e A).symm) (by
    intro A B a b
    apply (e B).injective
    rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply])
  refine ⟨⟨f, g, testHom_ext ?_, testHom_ext ?_⟩, hf⟩
  · intro A a
    rw [← Category.assoc, hf, hg, Equiv.symm_apply_apply, Category.comp_id]
  · intro A a
    rw [← Category.assoc, hg, hf, Equiv.apply_symm_apply, Category.comp_id]

end Test

private def testEquiv {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (A : CommAlgCat.{u} k) : InvariantSummand.Test p A ≃ TestHom (Over.mk p) A where
  toFun x := Over.homMk x.val x.property
  invFun x := ⟨x.left, Over.w x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private structure Model (k : Type u) [Field k] (r n : ℕ) where
  X : Over (Spec (CommRingCat.of k))
  proj : IsProjectiveMorphism X.hom
  e : ∀ A : CommAlgCat.{u} k, Stage r n A ≃ TestHom X A
  nat : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (L : Stage r n A),
    e B (Stage.map f L) = (algSpec (CommRingCat.of k)).map f.op ≫ e A L
  bounds : ∀ W V : Set (Index r n), ∃ (Y : Over (Spec (CommRingCat.of k))) (j : Y ⟶ X),
    IsClosedImmersion j.left ∧ ∃ e' : ∀ A : CommAlgCat.{u} k,
      InvariantSummand.Bounded (shift r n k) W V A ≃ TestHom Y A,
      ∀ A U, e' A U ≫ j = e A ((stageEquiv r n A).symm U.val)

private lemma model_nonempty (h : InvariantSummand.ProjectiveStatement.{u})
    (k : Type u) [Field k] (r n : ℕ) : Nonempty (Model k r n) := by
  obtain ⟨X, p, pt, hn, ⟨m, i, hi, hip⟩, hc⟩ := h (shift r n k)
  refine ⟨⟨Over.mk p, projective_of_embedding i hip, fun A =>
    (stageEquiv r n A).trans ((pt A).trans (testEquiv p A)), ?_, ?_⟩⟩
  · intro A B f L
    simp only [Equiv.trans_apply, stageEquiv_map]
    exact Over.OverMorphism.ext (hn f _)
  · intro W V
    obtain ⟨Y, j, hj, e', -, he⟩ := hc W V
    refine ⟨Over.mk (j ≫ p), Over.homMk j rfl, hj, fun A =>
      (e' A).trans (testEquiv (j ≫ p) A), ?_⟩
    intro A U
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext (he A U)

private def widen (L : Stage r n A) : Stage r (n + 1) A :=
  ⟨L.val, HasBounds.mono L.property (Nat.le_succ _)⟩

private lemma widen_injective : Function.Injective (widen (r := r) (n := n) (A := A)) := by
  rintro ⟨L, hL⟩ ⟨M, hM⟩ h
  have he : L = M := congrArg (fun l : Stage r (n + 1) A => l.val) h
  exact Subtype.ext he

private def lowerCoords (r n : ℕ) : Set (Index r (n + 1)) :=
  {i | i.1.val = n + n + 1}

private def upperCoords (r n : ℕ) : Set (Index r (n + 1)) := {i | i.1.val ≠ 0}

set_option maxHeartbeats 600000 in
private def previousEquiv (r n : ℕ) (A : CommAlgCat.{u} k) : Stage r n A ≃
    InvariantSummand.Bounded (shift r (n + 1) k) (lowerCoords r n) (upperCoords r n) A := by
  let f : Stage r n A → InvariantSummand.Bounded (shift r (n + 1) k)
      (lowerCoords r n) (upperCoords r n) A := fun L =>
    ⟨stageEquiv r (n + 1) A (widen L), (previous_bound (widen L).property).mp L.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro L M he
    have hw : widen L = widen M := (stageEquiv r (n + 1) A).injective (congrArg Subtype.val he)
    exact widen_injective hw
  · rintro ⟨U, hU⟩
    obtain ⟨L, rfl⟩ := (stageEquiv r (n + 1) A).surjective U
    exact ⟨⟨L.val, (previous_bound L.property).mpr hU⟩, Subtype.ext rfl⟩

private lemma transition (M : Model k r n) (N : Model k r (n + 1)) :
    ∃ j : M.X ⟶ N.X, IsClosedImmersion j.left ∧
      ∀ (A : CommAlgCat.{u} k) (L : Stage r n A), M.e A L ≫ j = N.e A (widen L) := by
  obtain ⟨Y, j, hj, e', he⟩ := N.bounds (lowerCoords r n) (upperCoords r n)
  let E (A : CommAlgCat.{u} k) : TestHom M.X A ≃ TestHom Y A :=
    (M.e A).symm.trans ((previousEquiv r n A).trans (e' A))
  have hE (A : CommAlgCat.{u} k) (L : Stage r n A) :
      E A (M.e A L) ≫ j = N.e A (widen L) := by
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, he]
    exact congrArg (N.e A) ((stageEquiv r (n + 1) A).symm_apply_apply (widen L))
  have nat : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : TestHom M.X A),
      E B ((algSpec (CommRingCat.of k)).map f.op ≫ x) =
        (algSpec (CommRingCat.of k)).map f.op ≫ E A x := by
    intro A B f x
    obtain ⟨L, rfl⟩ := (M.e A).surjective x
    suffices ∀ a b : TestHom Y B, a ≫ j = b ≫ j → a = b by
      apply this
      rw [← M.nat, hE, Category.assoc, hE, ← N.nat]
      rfl
    intro a b hab
    apply Over.OverMorphism.ext
    exact (cancel_mono j.left).mp (congrArg (fun q : TestHom N.X B => q.left) hab)
  obtain ⟨i, hi⟩ := iso_tests (X := M.X) (Y := Y) E (fun f x => nat f x)
  refine ⟨i.hom ≫ j, ?_, fun A L => ?_⟩
  · rw [Over.comp_left]
    exact IsClosedImmersion.comp _ _
  · rw [← Category.assoc, hi, hE]

private lemma projectiveStages (h : InvariantSummand.ProjectiveStatement.{u}) :
    LatticeProjectiveStatement.{u} := by
  intro k _ r
  let M (n : ℕ) : Model k r n := Classical.choice (model_nonempty h k r n)
  choose step closed compat using fun n => transition (M n) (M (n + 1))
  let points (n : ℕ) (A : CommAlgCat.{u} k) (x : TestHom (M n).X A) : Lattice r A :=
    (((M n).e A).symm x).val
  have pts (n : ℕ) (A : CommAlgCat.{u} k) (L : Stage r n A) :
      points n A ((M n).e A L) = L.val := by simp [points]
  have range (n : ℕ) (A : CommAlgCat.{u} k) : Set.range (points n A) =
      {L : Lattice r A | Bounded n L} := by
    ext L
    constructor
    · rintro ⟨x, rfl⟩
      exact (((M n).e A).symm x).property
    · intro hL
      exact ⟨_, pts n A ⟨L, hL⟩⟩
  refine ⟨{ X := fun n => (M n).X
            step := step
            closed := closed
            points := points
            injective := ?_
            natural := ?_
            compatible := ?_
            exhaustive := ?_ }, fun n => (M n).proj, range⟩
  · intro n A x y hxy
    exact ((M n).e A).symm.injective (Subtype.ext hxy)
  · intro n A B f x
    obtain ⟨L, rfl⟩ := ((M n).e A).surjective x
    rw [pts, ← (M n).nat, pts]
    rfl
  · intro n A x
    obtain ⟨L, rfl⟩ := ((M n).e A).surjective x
    rw [compat, pts, pts]
    rfl
  · intro A L
    obtain ⟨n, hn⟩ := (latticeBounds L).1
    exact ⟨n, _, pts n A ⟨L, hn⟩⟩

end Lattice

/-- Bounded lattices give an exhaustive projective presentation with closed transitions. -/
theorem latticeProjective : LatticeProjectiveStatement.{u} :=
  Lattice.projectiveStages InvariantSummand.projective

end Langlands.GroupScheme.Loop
