import Langlands.Ngo.Hitchin.ReductionLifting.Preliminary

/-! # Realizing the corrected transition and the prescribed comparison -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pair
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base

namespace Langlands.Ngo.Hitchin.ReductionLifting
open Cover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {S : Scheme.{u}} {U V Y Y₀ V₀ Z : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {t : Y₀ ⟶ Y} {a : U ⟶ Y}
  {P₀ : Fiber J Y₀} {Q : Fiber K Y} {i : J ⟶ K} {p : ReducedFrame D s t P₀ a}
  {q : U ⟶ total Q} {r : Transition a J} {F : total P₀ ⟶ total Q}

/-- A lift expressed by maps between total spaces over the original base. -/
def Lifts (i : J ⟶ K) (t : Y₀ ⟶ Y) (P₀ : Fiber J Y₀) (Q : Fiber K Y)
    (F : total P₀ ⟶ total Q) : Prop :=
  ∃ (P : Fiber J Y) (A : total P ⟶ total Q) (e : total P₀ ⟶ total P),
    A ≫ π Q = π P ∧ Equivariance i P Q A ∧ e ≫ π P = π P₀ ≫ t ∧
      Equivariance (𝟙 J) P₀ P e ∧ e ≫ A = F

namespace ReducedFrame.Compatible

variable (H : p.Compatible i q r) {f : V ⟶ U} {R : Transition (f ≫ a) J}

private lemma image_frames (hR : H.problem.Solves f R) :
    Frames (f ≫ a) Q (f ≫ q) (R.hom ≫ i.hom.hom) := by
  intro Z u v h
  have he := (hR.fits u v h (Problem.via h)).1
  rw [← Category.assoc, Transition.eval, he, ← Category.assoc v, ← Category.assoc u]
  exact H.image _ _ (Problem.via h)

private lemma red_frames (hR : H.problem.Solves f R) (j : V₀ ⟶ V) (b : V₀ ⟶ Y₀)
    (hb : j ≫ f ≫ a = b ≫ t) (hv : D.Vanishes ((j ≫ f).left ≫ a.left ≫ s))
    {P : Fiber J Y} {z : V ⟶ total P} (hz : Frames (f ≫ a) P z R.hom) :
    ∃ k : Pair b ⟶ J.X, Frames b P₀ (p.pt (j ≫ f) hv) k ∧
      Frames b P (j ≫ z) (k ≫ 𝟙 J.X) := by
  have e {Z : Over S} (u v : Z ⟶ V₀) (h : u ≫ b = v ≫ b) :
      (u ≫ j) ≫ f ≫ a = (v ≫ j) ≫ f ≫ a := by
    rw [Category.assoc, Category.assoc, hb, ← Category.assoc, h, Category.assoc]
  have van {Z : Over S} (u : Z ⟶ V₀) : D.Vanishes ((u ≫ j ≫ f).left ≫ a.left ≫ s) := by
    simpa only [Over.comp_left, Category.assoc] using hv.pre u.left
  refine ⟨(R.pull b j e).hom, ?_, ?_⟩
  · intro Z u v h
    have h₁ := e u v h
    have hu : D.Vanishes (((u ≫ j) ≫ f).left ≫ a.left ≫ s) := by rw [Category.assoc]; exact van u
    have hv' : D.Vanishes (((v ≫ j) ≫ f).left ≫ a.left ≫ s) := by rw [Category.assoc]; exact van v
    have he := (hR.fits _ _ h₁ (Problem.via h₁)).2 hv'
    rw [Transition.eval, p.nat u _ hv (van u), p.nat v _ hv (van v)]
    change act P₀ (R.val _ _ h₁) _ = _
    rw [he]
    simpa only [problem, Category.assoc] using H.red _ _ (Problem.via h₁) hu hv'
  · intro Z u v h
    change act P ((pair b u v h) ≫ (R.pull b j e).hom ≫ 𝟙 _) _ = _
    rw [Category.comp_id, Transition.eval]
    have he := hz _ _ (e u v h)
    rw [Transition.eval, Category.assoc, Category.assoc] at he
    exact he

/-- Descend the two frame maps, first over the family and then on its reduction. -/
theorem realize [Mono t] [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [Flat (f ≫ a).left] [LocallyOfFinitePresentation (f ≫ a).left] [Surjective (f ≫ a).left]
    (hR : H.problem.Solves f R) (ht : D.Vanishes (t.left ≫ s))
    (hf : Equivariance i P₀ Q F) (he : p.Extends F q) (hq : q ≫ π Q = a) : Lifts i t P₀ Q F := by
  obtain ⟨P, z, hz, hz'⟩ := Cover.realize (f ≫ a) R.hom hR.law.cocycle
  obtain ⟨A, hA, eA, ha⟩ := descend (f ≫ a) hz (𝟙 Y) (q := f ≫ q)
    (by rw [Category.assoc, hq, Category.comp_id]) hz' (H.image_frames hR)
  rw [Category.comp_id] at hA
  let j := pullback.fst (f ≫ a) t
  let b := pullback.snd (f ≫ a) t
  have hb : j ≫ f ≫ a = b ≫ t := pullback.condition
  have hv : D.Vanishes ((j ≫ f).left ≫ a.left ≫ s) := by
    rw [← Category.assoc, ← Over.comp_left, Category.assoc j, hb, Over.comp_left, Category.assoc]
    exact ht.pre b.left
  let y := p.pt (j ≫ f) hv
  have hy : y ≫ π P₀ = b := by
    apply (cancel_mono t).mp
    rw [Category.assoc, p.proj_eq, Category.assoc, hb]
  have : Flat b.left := MorphismProperty.of_isPullback (left_pb _ _) ‹Flat (f ≫ a).left›
  have : LocallyOfFinitePresentation b.left := MorphismProperty.of_isPullback (left_pb _ _)
    ‹LocallyOfFinitePresentation (f ≫ a).left›
  have : Surjective b.left := MorphismProperty.of_isPullback (left_pb _ _) ‹Surjective (f ≫ a).left›
  obtain ⟨k, hy', hz₀⟩ := H.red_frames hR j b hb hv hz'
  obtain ⟨e, eπ, ee, ey⟩ := descend b hy t (i := 𝟙 J) (q := j ≫ z) (by rw [Category.assoc, hz, hb]) hy' hz₀
  refine ⟨P, A, e, hA, eA, eπ, ee, frame_ext b hy ?_ hf ?_⟩
  · intro Z g u
    rw [← Category.assoc, ee]
    change act P (g ≫ 𝟙 _) (u ≫ e) ≫ A = _
    rw [Category.comp_id, eA, Category.assoc]
  · rw [← Category.assoc, ey, Category.assoc, ha, he _ hv, Category.assoc]

end ReducedFrame.Compatible

/-- Lift a reduction on a separated family affine over a quasi-compact base with
all open subsets of affine opens affine. -/
theorem lift_total [CompactSpace S] [CompactSpace Y.left] [Y.left.IsSeparated] [IsAffineHom Y.hom]
    [Smooth J.X.hom] [Smooth K.X.hom] [IsAffineHom J.X.hom] [IsAffineHom K.X.hom]
    [Smooth i.hom.hom.left] (hS : ∀ (A : S.Opens) (B : S.affineOpens), IsAffineOpen (A ⊓ B.1))
    {s₀ : Y₀.left ⟶ Spec (.of (D.C ⧸ D.I))} (ht : IsPullback s₀ t.left D.red s)
    (hf : Equivariance i P₀ Q F) (hF : F ≫ π Q = π P₀ ≫ t) : Lifts i t P₀ Q F := by
  have : Mono D.red := by unfold Param.red; infer_instance
  have : Mono t.left := ht.mono_snd_of_mono
  have : Mono t := Over.mono_of_mono_left t
  obtain ⟨U, a, hu, ha, hs, ⟨p⟩⟩ := ReducedFrame.exists_frame ht P₀
  obtain ⟨q, hq, he⟩ := p.extend F hF
  obtain ⟨r, H⟩ := p.exists_compatible F hf he hq
  obtain ⟨V, f, _, hfl, hl, hsurj, R, hR⟩ := H.problem.solve hS
  exact H.realize hR (ReducedFrame.vanishes ht) hf he hq

end Langlands.Ngo.Hitchin.ReductionLifting
