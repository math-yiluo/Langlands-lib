import Langlands.Endoscopy.MW.CentralTransport
import Langlands.Endoscopy.MW.CentralFibreProof
import Langlands.GroupScheme.Reductive.PinnedIsoAlignment

/-! # Correcting a two-sided comparison at a pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

namespace CentralFibre
variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
  {E : G ≅ H} {D : H ≅ J} {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
  {s g h : rationalPoints H} {t v : rationalPoints J}

private theorem reverse (A : G ≅ H) (B : H ≅ J) :
    (A ≪≫ B).symm = B.symm ≪≫ A.symm := rfl

private theorem fuse (x y : rationalPoints G) :
    G.innerIso x ≪≫ G.innerIso y = G.innerIso (y * x) := by
  apply Iso.ext
  rw [Iso.trans_hom, innerIso_mul_hom]

private theorem slide (A : G ≅ H) (x : rationalPoints G) :
    G.innerIso x ≪≫ A = A ≪≫ H.innerIso (rationalPoints.mapEquiv A x) := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, innerIso_hom_comp]
  rfl

private theorem inner_inv (x : rationalPoints G) : (G.innerIso x).symm = G.innerIso x⁻¹ := by
  apply Iso.ext
  rw [Iso.symm_hom, innerIso_inv_hom]

private theorem points_trans (A : G ≅ H) (B : H ≅ J) (x : rationalPoints G) :
    rationalPoints.mapEquiv (A ≪≫ B) x =
      rationalPoints.mapEquiv B (rationalPoints.mapEquiv A x) := by
  change x ≫ (A ≪≫ B).hom.hom.hom = (x ≫ A.hom.hom.hom) ≫ B.hom.hom.hom
  rw [Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]

private theorem points_inner (x y : rationalPoints G) :
    rationalPoints.mapEquiv (G.innerIso x) y = x * y * x⁻¹ := by
  change y ≫ (G.innerIso x).hom.hom.hom = _
  rw [comp_innerIso_hom, constantPoint_self]

private theorem points_match (hE : α ≪≫ E = E ≪≫ adjointAt β s) (x : rationalPoints G) :
    rationalPoints.mapEquiv E (rationalPoints.mapEquiv α x) =
      s * rationalPoints.mapEquiv β (rationalPoints.mapEquiv E x) * s⁻¹ := by
  rw [← points_trans, hE, points_trans, adjointAt, points_trans, points_inner]

private theorem adjoint_match (hE : α ≪≫ E = E ≪≫ adjointAt β s) (x : rationalPoints G) :
    adjointAt α x ≪≫ E = E ≪≫ adjointAt β (rationalPoints.mapEquiv E x * s) := by
  rw [adjointAt, Iso.trans_assoc, slide, ← Iso.trans_assoc, hE, adjointAt,
    Iso.trans_assoc, Iso.trans_assoc, fuse]
  rfl

private theorem corrected_match (hE : α ≪≫ E = E ≪≫ adjointAt β s) (x : rationalPoints G)
    (g : rationalPoints H) :
    adjointAt α x ≪≫ (E ≪≫ H.innerIso g) =
      (E ≪≫ H.innerIso g) ≪≫ adjointAt β (corrected β E s g x) := by
  rw [← Iso.trans_assoc, adjoint_match hE, adjointAt, adjointAt, Iso.trans_assoc,
    Iso.trans_assoc, Iso.trans_assoc, fuse, ← Iso.trans_assoc (H.innerIso g),
    slide, Iso.trans_assoc β, fuse, corrected, inv_mul_cancel_right]

private def onPoints (β : H ≅ H) (E : G ≅ H) (s g : rationalPoints H) :
    rationalPoints G ≃ rationalPoints H :=
  (((rationalPoints.mapEquiv E).toEquiv.trans (Equiv.mulRight s)).trans
    (Equiv.mulLeft g)).trans (Equiv.mulRight (rationalPoints.mapEquiv β g)⁻¹)

private theorem conj_map (hE : α ≪≫ E = E ≪≫ adjointAt β s) (g : rationalPoints H)
    (z x : rationalPoints G) :
    let f := rationalPoints.mapEquiv (E ≪≫ H.innerIso g)
    corrected β E s g (z * x * (rationalPoints.mapEquiv α z)⁻¹) =
      f z * corrected β E s g x * (rationalPoints.mapEquiv β (f z))⁻¹ := by
  dsimp only
  rw [points_trans, points_inner, corrected, corrected, map_mul, map_mul, map_inv,
    points_match hE, map_mul, map_mul, map_inv]
  group

private theorem compose_points (hD : β ≪≫ D = D ≪≫ adjointAt φ t)
    (E : G ≅ H) (s g : rationalPoints H) (v : rationalPoints J) (x : rationalPoints G) :
    corrected φ D t v (corrected β E s g x) =
      corrected φ (E ≪≫ D) (rationalPoints.mapEquiv D s * t)
        (v * rationalPoints.mapEquiv D g) x := by
  unfold corrected
  rw [points_trans, map_mul, map_mul, map_mul, map_inv, points_match hD, map_mul]
  group

private theorem adjust_points (β : H ≅ H) (E : G ≅ H) (s g h : rationalPoints H)
    (x : rationalPoints G) :
    corrected β (E ≪≫ H.innerIso h) (h * s * (rationalPoints.mapEquiv β h)⁻¹) g x =
      corrected β E s (g * h) x := by
  unfold corrected
  rw [points_trans, points_inner, map_mul]
  group

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {r : SplitPinning J}

private def Pinned (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H) : Prop :=
  ∃ a : p.Iso q, a.groupIso = E

private theorem Pinned.comp (hE : Pinned p q E) (hD : Pinned q r D) :
    Pinned p r (E ≪≫ D) := by
  obtain ⟨a, rfl⟩ := hE
  obtain ⟨b, rfl⟩ := hD
  exact ⟨a.trans b, rfl⟩

variable [IsAlgClosed k]

theorem alignment (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H) :
    ∃ g, Aligns p q E g := by
  obtain ⟨_, _, e, _, _, he⟩ := p.exists_inner_comp_based q E
  let a := p.isoOfRootDatumEquiv q e he
  let A := a.groupIso.symm ≪≫ E
  let b := q.isoOfBasedRootDatumAut (pinningProjection q (Aut.of A))
  obtain ⟨g, hg⟩ := (pinningProjection.correction q A _).mpr rfl
  refine ⟨g, a.trans b, ?_⟩
  change a.groupIso ≪≫ b.groupIso = _
  change A ≪≫ H.innerIso g = b.groupIso at hg
  rw [← hg, show A = a.groupIso.symm ≪≫ E from rfl, ← Iso.trans_assoc, ← Iso.trans_assoc,
    Iso.self_symm_id, Iso.refl_trans]

private theorem Pinned.inverse (hE : Pinned p q E) : Pinned q p E.symm := by
  obtain ⟨_, b, _⟩ := alignment q p E.symm
  have h : Pinned q q (b.groupIso ≪≫ E) := Pinned.comp ⟨b, rfl⟩ hE
  obtain ⟨a, ha⟩ := h
  let u := pinningProjection q (Aut.of a.groupIso)
  have hu : (q.basedRootDatumAutLift u).asIso = b.groupIso ≪≫ E :=
    (congrArg SplitPinning.Iso.groupIso (pinned_rigid q a)).symm.trans ha
  refine ⟨(q.isoOfBasedRootDatumAut u⁻¹).trans b, ?_⟩
  change (q.basedRootDatumAutLift u⁻¹).asIso ≪≫ b.groupIso = _
  rw [map_inv]
  change (q.basedRootDatumAutLift u).asIso.symm ≪≫ b.groupIso = _
  rw [hu, reverse, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

theorem alignment_central (hg : Aligns p q E g) (hh : Aligns p q E h) :
    g * h⁻¹ ∈ Subgroup.center (rationalPoints H) := by
  have hi : Pinned q q ((E ≪≫ H.innerIso h).symm ≪≫ (E ≪≫ H.innerIso g)) :=
    Pinned.comp (Pinned.inverse hh) hg
  rw [reverse, Iso.trans_assoc, ← Iso.trans_assoc E.symm,
    Iso.symm_self_id, Iso.refl_trans, inner_inv, fuse] at hi
  obtain ⟨a, ha⟩ := hi
  have hh' := congrArg SplitPinning.Iso.groupIso (pinned_rigid q a)
  rw [ha, pinningProjection.inner] at hh'
  change H.innerIso _ = (q.basedRootDatumAutLift 1).asIso at hh'
  rw [map_one] at hh'
  refine Subgroup.mem_center_iff.mpr fun y => ?_
  have he := (points_inner (g * h⁻¹) y).symm
  rw [hh', mul_inv_eq_iff_eq_mul] at he
  change _ = (y ≫ 𝟙 H.X) * _ at he
  rw [Category.comp_id] at he
  exact he.symm

private theorem agree (hg : Aligns p q E g) (hh : Aligns p q E h)
    {x : rationalPoints G} {y z : Origins q β}
    (hy : y.val = corrected β E s g x) (hz : z.val = corrected β E s h x) :
    classOf y = classOf z := by
  apply Quot.sound
  refine ⟨⟨_, alignment_central hh hg⟩, ?_⟩
  rw [hy, hz]
  change (h * g⁻¹) * corrected β E s g x * (rationalPoints.mapEquiv β (h * g⁻¹))⁻¹ =
    corrected β E s h x
  unfold corrected
  rw [map_mul, map_inv]
  group

theorem Carries.unique {a b : Centre p α → Centre q β}
    (ha : Carries p q α β E s a) (hb : Carries p q α β E s b) : a = b := by
  obtain ⟨g, hg⟩ := alignment p q E
  funext u
  refine Quot.inductionOn u fun x => ?_
  obtain ⟨y, hy, ey⟩ := ha g hg x
  obtain ⟨z, hz, ez⟩ := hb g hg x
  exact ey.trans ((agree hg hg hy hz).trans ez.symm)

omit [IsAlgClosed k] in
theorem Carries.adjust {a : Centre p α → Centre q β}
    (ha : Carries p q α β E s a) (v : rationalPoints H) :
    Carries p q α β (E ≪≫ H.innerIso v) (v * s * (rationalPoints.mapEquiv β v)⁻¹) a := by
  intro g hg x
  unfold Aligns at hg
  rw [Iso.trans_assoc, fuse] at hg
  obtain ⟨y, hy, ey⟩ := ha (g * v) hg x
  exact ⟨y, hy.trans (adjust_points _ _ _ _ _ _).symm, ey⟩

theorem Carries.comp {a : Centre p α → Centre q β} {b : Centre q β → Centre r φ}
    (ha : Carries p q α β E s a) (hb : Carries q r β φ D t b)
    (hD : β ≪≫ D = D ≪≫ adjointAt φ t) :
    Carries p r α φ (E ≪≫ D) (rationalPoints.mapEquiv D s * t) (b ∘ a) := by
  obtain ⟨g, hg⟩ := alignment p q E
  intro w hw x
  let v := w * (rationalPoints.mapEquiv D g)⁻¹
  have hv : Aligns q r D v := by
    have hi : Pinned q r ((E ≪≫ H.innerIso g).symm ≪≫ ((E ≪≫ D) ≪≫ J.innerIso w)) :=
      Pinned.comp (Pinned.inverse hg) hw
    rw [reverse, Iso.trans_assoc, ← Iso.trans_assoc E.symm,
      ← Iso.trans_assoc E.symm, Iso.symm_self_id, Iso.refl_trans, inner_inv,
      ← Iso.trans_assoc, slide, Iso.trans_assoc, fuse, map_inv] at hi
    exact hi
  obtain ⟨y, hy, ey⟩ := ha g hg x
  obtain ⟨z, hz, ez⟩ := hb v hv y
  refine ⟨z, ?_, by rw [Function.comp_apply, ey, ez]⟩
  rw [hz, hy, compose_points hD]
  unfold v
  rw [inv_mul_cancel_right]

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

private theorem origin_iff (hE : α ≪≫ E = E ≪≫ adjointAt β s) (hg : Aligns p q E g)
    (x : rationalPoints G) :
    (∀ a, x * rationalPoints.mapEquiv α a = pinned p α a * x) ↔
    ∀ a, corrected β E s g x * rationalPoints.mapEquiv β a =
      pinned q β a * corrected β E s g x := by
  rw [fibre_iff, fibre_iff]
  have hj : Pinned p q (E ≪≫ H.innerIso g) := hg
  constructor
  · intro hx
    have h := hj.inverse.comp (Pinned.comp hx hj)
    rw [corrected_match hE, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] at h
    exact h
  · intro hx
    have h := (hj.comp hx).comp hj.inverse
    rw [← corrected_match hE, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h
    exact h

def originEquiv (hE : α ≪≫ E = E ≪≫ adjointAt β s) (hg : Aligns p q E g) :
    Origins p α ≃ Origins q β :=
  Equiv.subtypeEquiv (onPoints β E s g) (origin_iff hE hg)

private theorem related_map (hE : α ≪≫ E = E ≪≫ adjointAt β s) (hg : Aligns p q E g)
    (x y : Origins p α) :
    Related _ _ x y ↔ Related _ _ (originEquiv hE hg x) (originEquiv hE hg y) := by
  let f := Subgroup.centerCongr (rationalPoints.mapEquiv (E ≪≫ H.innerIso g))
  have aux (z : Subgroup.center (rationalPoints G)) :
      z.val * x.val * (rationalPoints.mapEquiv α z.val)⁻¹ = y.val ↔
      (f z).val * (originEquiv hE hg x).val *
        (rationalPoints.mapEquiv β (f z).val)⁻¹ = (originEquiv hE hg y).val := by
    rw [← (onPoints β E s g).injective.eq_iff]
    exact iff_of_eq (congrArg (fun t => t = corrected β E s g y.val) (conj_map hE g z.val x.val))
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨f z, (aux z).mp hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := f.surjective z
    exact ⟨w, (aux w).mpr hz⟩

def centreEquiv (hE : α ≪≫ E = E ≪≫ adjointAt β s) (hg : Aligns p q E g) :
    Centre p α ≃ Centre q β :=
  Quot.congr (originEquiv hE hg) (related_map hE hg)

theorem centreEquiv_spec (hE : α ≪≫ E = E ≪≫ adjointAt β s) (hg : Aligns p q E g) :
    Carries p q α β E s (centreEquiv hE hg) := by
  intro h hh x
  refine ⟨originEquiv hE hh x, rfl, ?_⟩
  exact agree hg hh (x := x.val) (s := s) (y := originEquiv hE hg x) rfl rfl

end CentralFibre

open CentralFibre

theorem centralTransport : CentralTransportStatement.{u} := by
  intro k _ _ G H _ _ _ _ p q E
  refine ⟨alignment p q E, fun _ _ => alignment_central, ?_⟩
  intro α β s hE
  obtain ⟨g, hg⟩ := alignment p q E
  refine ⟨⟨centreEquiv hE hg, centreEquiv_spec hE hg, ?_⟩,
    fun _ hh => ⟨originEquiv hE hh, fun x => rfl⟩, ?_⟩
  · intro b hb
    exact Equiv.ext (congrFun (hb.unique (centreEquiv_spec hE hg)))
  · intro a ha
    refine ⟨ha.adjust, ?_⟩
    intro J _ _ r φ D t hD b hb
    exact ha.comp hb hD

end Langlands.Endoscopy.MW
