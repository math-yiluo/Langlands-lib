import Langlands.GroupScheme.OrbitGerbeInduction
import Langlands.GroupScheme.OrbitFrameTorsorProof
import Langlands.GroupScheme.TorsorTwistProof

/-! # The orbit gerbe by induction and recovery of frames -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {k : H ⟶ G} {y : 𝟙_ (Over S) ⟶ Z}
  {Q R : FppfTorsor H} {A B : QuotientObject G Z}

theorem IsFrameMap.localFrame {j : Q.X ⟶ A.P.X} (hj : IsFrameMap k y Q A j) :
    HasLocalFrame y A :=
  ⟨Q.X, Q.flat, Q.lfp, Q.surjective, j, hj.frame⟩

theorem IsFrameMap.precomp {j : R.X ⟶ A.P.X} (hj : IsFrameMap k y R A j) (f : Q ⟶ R) :
    IsFrameMap k y Q A (f.iso.hom ≫ j) where
  frame := by rw [Category.assoc, hj.frame, ← Category.assoc, comp_toUnit]
  equivariant := by
    intro V h t
    rw [← Category.assoc, f.equivariant, hj.equivariant, Category.assoc]

theorem IsFrameMap.postcomp {j : Q.X ⟶ A.P.X} (hj : IsFrameMap k y Q A j) (f : A ⟶ B) :
    IsFrameMap k y Q B (j ≫ f.e.iso.hom) where
  frame := by rw [Category.assoc, f.comm, hj.frame]
  equivariant := by
    intro V h t
    rw [← Category.assoc, hj.equivariant, f.e.equivariant, Category.assoc]

theorem HasLocalFrame.bundle [Smooth H.X.hom] (hk : IsOrbitStabilizer k y)
    (ha : HasLocalFrame y A) :
    Nonempty (FrameBundle k A.P A.a.hom (toUnit A.P.X ≫ y)) := by
  have he {V : Over S} (x : V ⟶ A.P.X) : x ≫ toUnit A.P.X ≫ y = toUnit V ≫ y := by
    rw [← Category.assoc, comp_toUnit]
  suffices ∃ D : FrameBundle k A.P A.a.hom (toUnit A.P.X ≫ y), Smooth D.Q.X.hom from
    ⟨this.choose⟩
  apply orbitFrameTorsor k A.P A.a.hom _
  · obtain ⟨U, hu, hf, hs, x, hx⟩ := ha
    exact ⟨U, hu, hf, hs, x, hx.trans (he x).symm⟩
  · intro V x hx h
    rw [A.a.equivariant, hx, he, he]
    exact (hk.2 _).mpr ⟨h, rfl⟩
  · intro V x z hx hz
    obtain ⟨g, hg, hu⟩ := A.P.simplyTransitive x z
    have hfix : g • (toUnit V ≫ y) = toUnit V ≫ y := by
      rw [← he x, ← hx, ← A.a.equivariant, hg, hz, he, hx, he]
    obtain ⟨h, hh⟩ := (hk.2 _).mp hfix
    refine ⟨h, by simpa only [hh] using hg, ?_⟩
    intro h' hh'
    have := hk.1
    exact (cancel_mono k.hom.hom).mp ((hu _ hh').trans hh.symm)

private theorem lift_bundle (D : FrameBundle k A.P A.a.hom (toUnit A.P.X ≫ y))
    {j : Q.X ⟶ A.P.X} (hj : IsFrameMap k y Q A j) :
    ∃ f : Q ⟶ D.Q, f.iso.hom ≫ D.j = j := by
  obtain ⟨w, hw⟩ := D.lift j (by rw [hj.frame, ← Category.assoc, comp_toUnit])
  let a : Q.EquivariantMap D.Q.X := {
    hom := w
    equivariant := by
      intro V h t
      apply (cancel_mono D.j).mp
      rw [Category.assoc, hw, hj.equivariant, D.equivariant, Category.assoc, hw] }
  exact ⟨a.toHom, hw⟩

theorem IsFrameMap.lift [Smooth H.X.hom] (hk : IsOrbitStabilizer k y)
    {i : Q.X ⟶ A.P.X} {j : R.X ⟶ A.P.X}
    (hi : IsFrameMap k y Q A i) (hj : IsFrameMap k y R A j) :
    ∃! f : Q ⟶ R, f.iso.hom ≫ j = i := by
  obtain ⟨D⟩ := hi.localFrame.bundle hk
  obtain ⟨a, ha⟩ := lift_bundle D hi
  obtain ⟨b, hb⟩ := lift_bundle D hj
  have : Mono j := hb ▸ inferInstanceAs (Mono (b.iso.hom ≫ D.j))
  refine ⟨a ≫ b.symm, ?_, ?_⟩
  · change (a.iso.hom ≫ b.iso.inv) ≫ j = i
    rw [← hb, Category.assoc, b.iso.inv_hom_id_assoc, ha]
  · intro f hf
    apply Hom.ext
    apply Iso.ext
    apply (cancel_mono j).mp
    change f.iso.hom ≫ j = (a.iso.hom ≫ b.iso.inv) ≫ j
    rw [hf, ← hb, Category.assoc, b.iso.inv_hom_id_assoc, ha]

namespace OrbitPresentation

variable (D : ∀ Q : FppfTorsor H, OrbitPresentation k y Q)

private def map (f : Q ⟶ R) : (D Q).A ⟶ (D R).A :=
  ((D Q).extend _ _ ((D R).isFrame.precomp f)).choose

private theorem map_eq (f : Q ⟶ R) :
    (D Q).j ≫ (map D f).e.iso.hom = f.iso.hom ≫ (D R).j :=
  ((D Q).extend _ _ ((D R).isFrame.precomp f)).choose_spec.1

private theorem eq_map (f : Q ⟶ R) (g : (D Q).A ⟶ (D R).A)
    (hg : (D Q).j ≫ g.e.iso.hom = f.iso.hom ≫ (D R).j) : g = map D f :=
  ((D Q).extend _ _ ((D R).isFrame.precomp f)).choose_spec.2 g hg

/-- Send an arrow to the unique extension of its map on frames. -/
def inductionFunctor : FppfTorsor H ⥤ QuotientObject G Z where
  obj Q := (D Q).A
  map f := map D f
  map_id Q := by
    symm
    apply eq_map
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
  map_comp {Q R L} f g := by
    symm
    apply eq_map
    change (D Q).j ≫ (map D f).e.iso.hom ≫ (map D g).e.iso.hom =
      (f.iso.hom ≫ g.iso.hom) ≫ (D L).j
    rw [← Category.assoc, map_eq, Category.assoc, map_eq, Category.assoc]

theorem isOrbitInduction [Smooth H.X.hom] (hk : IsOrbitStabilizer k y) :
    IsOrbitInduction k y (inductionFunctor D) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, fun Q => (D Q).j, fun Q => (D Q).isFrame,
    fun f => (map_eq D f).symm⟩
  · intro Q R g
    obtain ⟨f, hf, _⟩ := IsFrameMap.lift hk ((D Q).isFrame.postcomp g) (D R).isFrame
    exact ⟨f, (eq_map D f g hf.symm).symm⟩
  · intro Q R f g he
    change map D f = map D g at he
    apply (IsFrameMap.lift hk ((D R).isFrame.precomp f) (D R).isFrame).unique rfl
    rw [← map_eq, ← map_eq, he]
  · intro A
    constructor
    · rintro ⟨Q, ⟨e⟩⟩
      exact ((D Q).isFrame.postcomp e.hom).localFrame
    · intro ha
      obtain ⟨B⟩ := ha.bundle hk
      have hB : IsFrameMap k y B.Q A B.j :=
        ⟨by rw [B.frame, ← Category.assoc, comp_toUnit], B.equivariant⟩
      obtain ⟨f, _, _⟩ := (D B.Q).extend A B.j hB
      exact ⟨B.Q, ⟨⟨f, Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩⟩⟩

end OrbitPresentation

/-- The contracted product existence theorem suffices for fibrewise neutrality. -/
theorem orbitGerbe_of_twist (twist : TwistedTorsorStatement.{u}) : OrbitGerbeStatement.{u} := by
  intro S H G _ _ _ _ Z _ k y hk
  let D := fun Q : FppfTorsor H => (OrbitPresentation.nonempty_of_twist twist hk Q).some
  exact ⟨OrbitPresentation.inductionFunctor D, OrbitPresentation.isOrbitInduction D hk⟩

theorem orbitGerbe : OrbitGerbeStatement.{u} :=
  orbitGerbe_of_twist twistedTorsorStatement

end Langlands.GroupScheme.FppfTorsor
