import Langlands.Ngo.Hitchin.PicardModel.FiniteFrames
import Langlands.Ngo.Hitchin.PicardModel.ConnectedReductions

/-! # Picard components from lifting and comparing marked reductions -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.LangWeil.SpaceFamily (exists_lift_of_surjective)

namespace Langlands.Ngo.Hitchin.MarkedReduction
open Framing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))} (z : Z ⟶ X)
    {J K : CommGroupScheme X.left} (i : J ⟶ K) {S T : Over (Spec (.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "φ" => CommGroupScheme.groupHom i

/-- A frame along the marking lifts together with the torsor. -/
def Lifts : Prop :=
  ∀ (S : Over (Spec (.of k))) (Q : Bun X K.toGrp S) (m : (baseMarks z).obj S ⟶ Q.X),
    ∃ (P : Bun X J.toGrp S) (a : Along ((GroupScheme.baseChange (family X S).hom).map φ) P Q)
      (n : (baseMarks z).obj S ⟶ P.X), n ≫ a.hom = m

/-- The reduction is defined over the entire parameter scheme. A compatible
frame of the reduction need only exist separately at each rational point. -/
def FibreLifts : Prop :=
  ∀ (S : Over (Spec (.of k))) (Q : Bun X K.toGrp S) (m : (baseMarks z).obj S ⟶ Q.X),
    ∃ (P : Bun X J.toGrp S) (a : Along ((GroupScheme.baseChange (family X S).hom).map φ) P Q),
      ∀ t : pt ⟶ S, ∃ n : Over.mk z.left ⟶ ((picardFiber X J t).obj P).X,
        n.left ≫ FppfTorsor.projection J.toGrp (parameterFiber X t) P ≫ a.hom.left =
          (parameterFiber Z t).left ≫ m.left

/-- Two reductions on the curve admitting frames with the same image
along the mark have isomorphic source torsors. -/
def Determines : Prop :=
  ∀ (Q : FppfTorsor K.toGrp) (P R : FppfTorsor J.toGrp)
    (a : Along φ P Q) (b : Along φ R Q) (m : Over.mk z.left ⟶ P.X) (n : Over.mk z.left ⟶ R.X),
    m ≫ a.hom = n ≫ b.hom → Nonempty (P ≅ R)

/-- The reduction is defined over the entire parameter scheme, together with
sections over an fppf cover whose images extend the frame along the mark. -/
def CoverLifts : Prop :=
  ∀ (S : Over (Spec (.of k))) (Q : Bun X K.toGrp S) (m : (baseMarks z).obj S ⟶ Q.X),
    ∃ (P : Bun X J.toGrp S) (a : Along ((GroupScheme.baseChange (family X S).hom).map φ) P Q)
      (U : Over (family X S).left) (_ : Flat U.hom) (_ : LocallyOfFinitePresentation U.hom)
      (_ : Surjective U.hom) (u : U ⟶ P.X),
      ∀ ⦃D : Over (family X S).left⦄ (g : D ⟶ U) (c : D ⟶ (baseMarks z).obj S),
        g ≫ u ≫ a.hom = c ≫ m

/-- A reduction with sections over an fppf cover whose images extend a frame
of the target, and a reduction with a frame lifting the same frame, have
isomorphic source torsors. -/
def AdaptedDetermines : Prop :=
  ∀ (Q : FppfTorsor K.toGrp) (P R : FppfTorsor J.toGrp)
    (a : Along φ P Q) (b : Along φ R Q) (m : Over.mk z.left ⟶ Q.X)
    (U : Over X.left) [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom]
    (p : U ⟶ P.X), (∀ ⦃D : Over X.left⦄ (g : D ⟶ U) (c : D ⟶ Over.mk z.left),
      g ≫ p ≫ a.hom = c ≫ m) →
    ∀ n : Over.mk z.left ⟶ R.X, n ≫ b.hom = m → Nonempty (P ≅ R)

private theorem mark_square (s : pt ⟶ S) :
    (parameterFiber Z s).left ≫ ((baseMarks z).obj S).hom =
      z.left ≫ (parameterFiber X s).left := by
  apply pullback.hom_ext <;> simp [parameterFiber, baseMarks]

private def atPoint (s : pt ⟶ S) (P : Bun X J.toGrp S) (m : (baseMarks z).obj S ⟶ P.X) :
    Over.mk z.left ⟶ ((picardFiber X J s).obj P).X :=
  (P.pullbackPointsEquiv (parameterFiber X s).left (Over.mk z.left)).symm
    (Over.homMk ((parameterFiber Z s).left ≫ m.left) (by rw [Category.assoc, Over.w, mark_square]; rfl))

private theorem atPoint_proj (s : pt ⟶ S) (P : Bun X J.toGrp S) (m : (baseMarks z).obj S ⟶ P.X) :
    (atPoint z s P m).left ≫ FppfTorsor.projection J.toGrp (parameterFiber X s) P =
      (parameterFiber Z s).left ≫ m.left :=
  congrArg (fun x => x.left) ((P.pullbackPointsEquiv (parameterFiber X s).left
    (Over.mk z.left)).apply_symm_apply (Over.homMk ((parameterFiber Z s).left ≫ m.left)
      (by rw [Category.assoc, Over.w, mark_square]; rfl)))

theorem fibreLifts_of_lifts (h : Lifts z i) : FibreLifts z i := by
  intro S Q m
  obtain ⟨P, a, n, hn⟩ := h S Q m
  refine ⟨P, a, fun t => ⟨atPoint z t P n, ?_⟩⟩
  rw [← Category.assoc, atPoint_proj, Category.assoc, ← hn, Over.comp_left]

private theorem fibreCover (s : pt ⟶ S) {P : Bun X J.toGrp S} {Q : Bun X K.toGrp S}
    (a : Along ((GroupScheme.baseChange (family X S).hom).map φ) P Q)
    (m : (baseMarks z).obj S ⟶ Q.X) (U : Over (family X S).left) [Flat U.hom]
    [LocallyOfFinitePresentation U.hom] [Surjective U.hom] (u : U ⟶ P.X)
    (hu : ∀ ⦃D : Over (family X S).left⦄ (g : D ⟶ U) (c : D ⟶ (baseMarks z).obj S),
      g ≫ u ≫ a.hom = c ≫ m) :
    ∃ (V : Over X.left) (_ : Flat V.hom) (_ : LocallyOfFinitePresentation V.hom)
      (_ : Surjective V.hom) (p : V ⟶ ((picardFiber X J s).obj P).X),
      ∀ ⦃D : Over X.left⦄ (g : D ⟶ V) (c : D ⟶ Over.mk z.left),
        (g ≫ p).left ≫ FppfTorsor.projection J.toGrp (parameterFiber X s) P ≫ a.hom.left =
          c.left ≫ (parameterFiber Z s).left ≫ m.left := by
  let f := (parameterFiber X s).left
  let V := (Over.pullback f).obj U
  have hw : (pullback.fst U.hom f ≫ u.left) ≫ P.X.hom = ((Over.map f).obj V).hom := by
    rw [Category.assoc, Over.w u, pullback.condition]
    rfl
  let x : (Over.map f).obj V ⟶ P.X := Over.homMk (pullback.fst U.hom f ≫ u.left) hw
  let p := (P.pullbackPointsEquiv f V).symm x
  have hp : p.left ≫ FppfTorsor.projection J.toGrp (parameterFiber X s) P =
      pullback.fst U.hom f ≫ u.left :=
    congrArg (fun y => y.left) ((P.pullbackPointsEquiv f V).apply_symm_apply x)
  refine ⟨V, inferInstanceAs (Flat (pullback.snd U.hom f)),
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd U.hom f)),
    inferInstanceAs (Surjective (pullback.snd U.hom f)), p, fun D g c => ?_⟩
  have hg : (g.left ≫ pullback.fst U.hom f) ≫ U.hom = (Over.mk (D.hom ≫ f)).hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f) (Over.w g)
  have hc : (c.left ≫ (parameterFiber Z s).left) ≫ ((baseMarks z).obj S).hom =
      (Over.mk (D.hom ≫ f)).hom := by
    rw [Category.assoc, mark_square, ← Category.assoc]
    exact congrArg (· ≫ f) (Over.w c)
  have h := congrArg (fun y => y.left)
    (hu (Over.homMk (U := Over.mk (D.hom ≫ f)) (V := U) _ hg)
      (Over.homMk (U := Over.mk (D.hom ≫ f)) (V := (baseMarks z).obj S) _ hc))
  simp only [Over.comp_left, Over.homMk_left, Category.assoc] at h
  rw [Over.comp_left, Category.assoc, ← Category.assoc p.left, hp, Category.assoc, h]

private theorem along_proj (s : pt ⟶ S) {P : Bun X J.toGrp S} {Q : Bun X K.toGrp S}
    (a : Along ((GroupScheme.baseChange (family X S).hom).map φ) P Q) :
    (picardFiberAlong X i s a).hom.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q =
      FppfTorsor.projection J.toGrp (parameterFiber X s) P ≫ a.hom.left := by
  exact pullback.lift_fst _ _ _

private theorem compare {U V W : Over X.left} (f : U ⟶ V) (g : V ⟶ W) (d : U ⟶ W)
    (h : f ≫ g = d) (Q : Fiber K.toGrp W) :
    ∃ e : (reindex K.toGrp f).obj ((reindex K.toGrp g).obj Q) ⟶ (reindex K.toGrp d).obj Q,
      e.iso.hom.left ≫ FppfTorsor.projection K.toGrp d Q =
        FppfTorsor.projection K.toGrp f ((reindex K.toGrp g).obj Q) ≫
          FppfTorsor.projection K.toGrp g Q := by
  subst d
  exact ⟨reindexCompHom K.toGrp f g Q, reindexComp_projection K.toGrp f g Q⟩

private theorem compareFiber (s : pt ⟶ S) (t : pt ⟶ T) (p : T ⟶ S) (h : t ≫ p = s)
    (Q : Bun X K.toGrp S) :
    ∃ e : (picardFiber X K t).obj ((Bun.restrict X K.toGrp p).obj Q) ⟶ (picardFiber X K s).obj Q,
      e.iso.hom.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q =
        FppfTorsor.projection K.toGrp (parameterFiber X t) ((Bun.restrict X K.toGrp p).obj Q) ≫
          FppfTorsor.projection K.toGrp ((Over.pullback X.hom).map p) Q := by
  have he : parameterFiber X t ≫ (Over.pullback X.hom).map p = parameterFiber X s := by
    rw [← h, ← parameterFiber_comp X t, ← parameterFiber_comp X (t ≫ p),
      Category.assoc, Functor.map_comp]
  obtain ⟨e, he⟩ := compare _ _ _ he Q
  exact ⟨(changeGroupFunctor (baseChangeIdIso K.toGrp)).map e, he⟩

private theorem liftPoint {Q : Bun X K.toGrp S} (D : FrameCover K.toGrp (baseMarks z) Q)
    (s : pt ⟶ S) (n : Over.mk z.left ⟶ ((picardFiber X K s).obj Q).X) :
    ∃ t : pt ⟶ D.D, t ≫ D.p = s ∧
      (parameterFiber Z t).left ≫ D.frame.left ≫
          FppfTorsor.projection K.toGrp ((Over.pullback X.hom).map D.p) Q =
        n.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q := by
  let r := (family Z pt).hom ≫ n.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q
  have hr : r ≫ Q.X.hom = ((baseMarks z).obj pt).hom ≫ ((Over.pullback X.hom).map s).left := by
    have hw : n.left ≫ pullback.snd Q.X.hom (parameterFiber X s).left = z.left := Over.w n
    unfold r FppfTorsor.projection
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc n.left, hw]
    have he := (baseMarks z).comm s
    rw [← he]
    have he' : (family Z pt).hom ≫ (parameterFiber Z s).left = (baseMarks z).map s := by
      change (parameterFiberIso Z).inv.left ≫ _ = ((Over.pullback Z.hom).map s).left
      rw [← parameterFiber_comp, Over.comp_left, ← Category.assoc]
      exact congrArg (fun f => f.left ≫ ((Over.pullback Z.hom).map s).left)
        (parameterFiberIso Z).inv_hom_id |>.trans (Category.id_comp _)
    rw [← he', Category.assoc, mark_square]
  obtain ⟨t, ht, he⟩ := D.lift s r hr
  refine ⟨t, ht, ?_⟩
  rw [← parameterFiber_comp, Over.comp_left, Category.assoc]
  erw [he]
  unfold r
  rw [← Category.assoc, Over.w]
  exact Category.id_comp (n.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q)

variable [IsAlgClosed k] [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]

private theorem frame [Smooth J.X.hom] [IsAffineHom J.X.hom] (P : FppfTorsor J.toGrp) :
    Nonempty (Over.mk z.left ⟶ P.X) := by
  have : IsAffineHom P.X.hom := P.affine
  have : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul J.toGrp P.X
    P.flat P.surjective inferInstance P.isIso_leftSMul
  let V := (Over.pullback z.left).obj P.X
  have : IsAffineHom V.hom := MorphismProperty.pullback_snd _ _ ‹IsAffineHom P.X.hom›
  have : Smooth V.hom := MorphismProperty.pullback_snd _ _ ‹Smooth P.X.hom›
  have : Surjective V.hom := MorphismProperty.pullback_snd _ _ P.surjective
  let R := FrameWeil.model Z.hom V
  have := R.smooth
  have := R.surjective
  obtain ⟨u, hu⟩ := exists_lift_of_surjective R.scheme.hom (Ω := k) (𝟙 _)
  let l := pullback.lift (Z.hom ≫ u) (𝟙 Z.left) (by rw [Category.assoc, hu,
    Category.comp_id, Category.id_comp] : (Z.hom ≫ u) ≫ R.scheme.hom = 𝟙 _ ≫ Z.hom)
  let e := FrameWeil.eval R
  refine ⟨Over.homMk (l ≫ e.left ≫ pullback.fst P.X.hom z.left) ?_⟩
  have he : e.left ≫ pullback.snd P.X.hom z.left = pullback.snd R.scheme.hom Z.hom := Over.w e
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.left, he,
    ← Category.assoc, pullback.lift_snd]
  exact Category.id_comp z.left

variable [Smooth J.X.hom] [IsAffineHom J.X.hom]

private theorem exhaustive (hd : Determines z i) {Q : Bun X K.toGrp S}
    (D : FrameCover K.toGrp (baseMarks z) Q) (P : Bun X J.toGrp D.D)
    (a : Along ((GroupScheme.baseChange (family X D.D).hom).map φ) P
      ((Bun.restrict X K.toGrp D.p).obj Q))
    (hm : ∀ t : pt ⟶ D.D, ∃ m : Over.mk z.left ⟶ ((picardFiber X J t).obj P).X,
      m.left ≫ FppfTorsor.projection J.toGrp (parameterFiber X t) P ≫ a.hom.left =
        (parameterFiber Z t).left ≫ D.frame.left)
    (s : pt ⟶ S) (R : FppfTorsor J.toGrp) (b : Along φ R ((picardFiber X K s).obj Q)) :
    ∃ t : pt ⟶ D.D, Nonempty ((picardFiber X J t).obj P ≅ R) := by
  obtain ⟨n⟩ := frame z R
  obtain ⟨t, ht, hl⟩ := liftPoint z D s (n ≫ b.hom)
  obtain ⟨e, he⟩ := compareFiber s t D.p ht Q
  let u := picardFiberAlong X i t a
  let v : Along φ ((picardFiber X J t).obj P) ((picardFiber X K s).obj Q) :=
    { hom := u.hom ≫ e.iso.hom
      equivariant := by
        intro W h p
        rw [← Category.assoc, u.equivariant, e.equivariant, Category.assoc] }
  obtain ⟨m, hm⟩ := hm t
  refine ⟨t, hd _ _ _ v b m n ?_⟩
  apply FramedTorsor.frame_ext K.toGrp (parameterFiber X s) (P := Q)
  rw [← hl]
  unfold v u
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, he,
    ← Category.assoc (picardFiberAlong X i t a).hom.left, along_proj, ← Category.assoc,
    hm, Category.assoc]

private theorem exhaustive_of_covers (hd : AdaptedDetermines z i) {Q : Bun X K.toGrp S}
    (D : FrameCover K.toGrp (baseMarks z) Q) (P : Bun X J.toGrp D.D)
    (a : Along ((GroupScheme.baseChange (family X D.D).hom).map φ) P
      ((Bun.restrict X K.toGrp D.p).obj Q))
    (hm : ∀ t : pt ⟶ D.D, ∃ (V : Over X.left) (_ : Flat V.hom)
      (_ : LocallyOfFinitePresentation V.hom) (_ : Surjective V.hom)
      (p : V ⟶ ((picardFiber X J t).obj P).X),
      ∀ ⦃E : Over X.left⦄ (g : E ⟶ V) (c : E ⟶ Over.mk z.left),
        (g ≫ p).left ≫ FppfTorsor.projection J.toGrp (parameterFiber X t) P ≫ a.hom.left =
          c.left ≫ (parameterFiber Z t).left ≫ D.frame.left)
    (s : pt ⟶ S) (R : FppfTorsor J.toGrp) (b : Along φ R ((picardFiber X K s).obj Q)) :
    ∃ t : pt ⟶ D.D, Nonempty ((picardFiber X J t).obj P ≅ R) := by
  obtain ⟨n⟩ := frame z R
  obtain ⟨t, ht, hl⟩ := liftPoint z D s (n ≫ b.hom)
  obtain ⟨e, he⟩ := compareFiber s t D.p ht Q
  let u := picardFiberAlong X i t a
  let v : Along φ ((picardFiber X J t).obj P) ((picardFiber X K s).obj Q) :=
    { hom := u.hom ≫ e.iso.hom
      equivariant := by
        intro W h p
        rw [← Category.assoc, u.equivariant, e.equivariant, Category.assoc] }
  obtain ⟨V, _, _, _, p, hp⟩ := hm t
  refine ⟨t, hd _ _ _ v b (n ≫ b.hom) V p ?_ n rfl⟩
  intro E g c
  apply FramedTorsor.frame_ext K.toGrp (parameterFiber X s) (P := Q)
  rw [Over.comp_left (f := c) (g := n ≫ b.hom), Category.assoc c.left, ← hl]
  have h := hp g c
  change (g ≫ p ≫ u.hom ≫ e.iso.hom).left ≫ _ = _
  simp only [Over.comp_left, Category.assoc] at h ⊢
  rw [he, ← Category.assoc (picardFiberAlong X i t a).hom.left, along_proj]
  simp only [Category.assoc]
  rw [reassoc_of% h]

variable [IsAffineHom K.X.hom] [Smooth K.X.hom] [GeometricallyConnected K.X.hom]

/-- If the marking allows lifts in families and determines reductions at
rational points, the universal frame gives a connected family meeting every
rational reduction. -/
theorem connected (hl : FibreLifts z i) (hd : Determines z i) [ConnectedSpace S.left]
    (Q : Bun X K.toGrp S) : Nonempty (ConnectedReductions i Q) := by
  let D := (baseFiniteMarks z).cover Q
  have : GeometricallyConnected D.p.left := (baseFiniteMarks z).cover_geometric Q
  have := D.smooth
  obtain ⟨P, a, hm⟩ := hl D.D ((Bun.restrict X K.toGrp D.p).obj Q) D.frame
  exact ⟨ConnectedReductions.of_smooth D.p P a (exhaustive z i hd D P a hm)⟩

/-- A finite locally free marking satisfying the two framed lifting and
comparison conditions gives bijectivity on Picard components. -/
theorem bijective (hl : FibreLifts z i) (hd : Determines z i) :
    Function.Bijective (picardComponentsMap X i) :=
  ConnectedReductions.bijective (fun _ _ Q => connected z i hl hd Q)

/-- With fibrewise lifts over fppf covers, every bundle over a connected
parameter scheme has a connected family of reductions meeting every rational
reduction. -/
theorem connected_of_covers (hl : CoverLifts z i) (hd : AdaptedDetermines z i)
    [ConnectedSpace S.left] (Q : Bun X K.toGrp S) : Nonempty (ConnectedReductions i Q) := by
  let D := (baseFiniteMarks z).cover Q
  have : GeometricallyConnected D.p.left := (baseFiniteMarks z).cover_geometric Q
  have := D.smooth
  obtain ⟨P, a, U, _, _, _, u, hu⟩ := hl D.D ((Bun.restrict X K.toGrp D.p).obj Q) D.frame
  exact ⟨ConnectedReductions.of_smooth D.p P a
    (exhaustive_of_covers z i hd D P a (fun t => fibreCover z i t a D.frame U u hu))⟩

/-- A finite locally free marking with lifts over fppf covers and the
corresponding comparison gives bijectivity on Picard components. -/
theorem bijective_of_covers (hl : CoverLifts z i) (hd : AdaptedDetermines z i) :
    Function.Bijective (picardComponentsMap X i) :=
  ConnectedReductions.bijective (fun _ _ Q => connected_of_covers z i hl hd Q)

end Langlands.Ngo.Hitchin.MarkedReduction
