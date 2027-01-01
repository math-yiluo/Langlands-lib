import Langlands.Stabilization.Descent.DescentChildFrame
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Reading the ordinary parameter in the given rational chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentChild

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic
open PrenormParameters InnerFormTransport

namespace Frame

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} {L : QuasiSplitChart F} (H : MW.Frame L)
  (D : TwistedInnerForm A.X.twist L) (M : Model H D) (C : Comparison M)

private theorem quasi (a : A.Point) : IsQuasiSemisimple A.X.twist a.val := by
  obtain ⟨B, T, i, j, h, e, d, he, hd⟩ := a.property
  exact ⟨B, T, i, j, h,
    (congrArg SubgroupFunctor.range he).trans (SubgroupFunctor.range_iso_comp e i),
    (congrArg SubgroupFunctor.range hd).trans (SubgroupFunctor.range_iso_comp d j)⟩

private def cls (a : A.Point) : MW.StableClasses A.X.group.reductive A.X.twist :=
  MW.cls _ ⟨a.val, quasi a⟩

private theorem cls_iff (a b : A.Point) : cls a = cls b ↔ A.X.space.orbit a = A.X.space.orbit b := by
  have h := (stableConjugacy A.X.group.reductive A.X.twist).1
  constructor
  · let orb : MW.StableClasses A.X.group.reductive A.X.twist → Set A.Point :=
      Quot.lift (fun s : MW.Semisimple A.X.twist =>
        {c : A.Point | StablyConjugate A.X.group.reductive A.X.twist s.val c.val}) (by
          intro p q he
          exact Set.ext fun _ => ⟨h.trans (h.symm he), h.trans he⟩)
    exact fun he => congrArg orb he
  · intro he
    have hb : b ∈ A.X.space.orbit a := by rw [he]; exact h.refl b.val
    exact Quot.sound hb

private theorem injection : ∃ χ : ↥A.X.space.Class ↪ Stab M.coords,
    ∀ a : A.Point, χ ⟨_, Set.mem_range_self a⟩ = C.phi (chiOrd A.X.group.reductive H D (cls a)) := by
  let rep := fun O : ↥A.X.space.Class => O.property.choose
  have hrep : ∀ O, A.X.space.orbit (rep O) = O.val := fun O => O.property.choose_spec
  have hi : Function.Injective (chiOrd A.X.group.reductive H D) :=
    ((mwPrenormRealization.{0}.2.2.choose_spec L).2 A.X.group.reductive D H).choose_spec.2.2.2.1
  refine ⟨⟨fun O => C.phi (chiOrd A.X.group.reductive H D (cls (rep O))), ?_⟩, ?_⟩
  · intro O U he
    apply Subtype.ext
    exact (hrep O).symm.trans (((cls_iff _ _).mp (hi (C.phi.injective he))).trans (hrep U))
  · intro a
    exact congrArg C.phi (congrArg (chiOrd A.X.group.reductive H D)
      ((cls_iff _ _).mpr (hrep ⟨_, Set.mem_range_self a⟩)))

omit [NumberField F] in
private theorem trivial_twist (h : L.twist = Iso.refl L.group) (x : Geom L.group) :
    geomAut L.twist x = x := by
  rw [geomAut_apply, h]
  exact Category.comp_id x

omit [NumberField F] in
private theorem torus_twist (h : L.twist = Iso.refl L.group) : H.T.twist = 1 := by
  apply MulEquiv.ext
  intro x
  apply H.geometric.1
  exact (H.geometric.2.2.1 x).trans (trivial_twist h _)

private def liftOrigin (h : L.twist = Iso.refl L.group) : Origin H →* H.T.Points :=
  QuotientGroup.lift (differences H) (centre H).subtype (by
    intro z hz
    obtain ⟨s, hs⟩ := hz
    change s.val / H.T.twist s.val = z.val at hs
    rw [torus_twist H h, MulAut.one_apply, div_self'] at hs
    exact hs.symm)

private def incl : H.T.Points →* Geom A.G :=
  (geomIso D.groupIso).symm.toMonoidHom.comp H.T.incl

private def origin (h : L.twist = Iso.refl L.group) (e : Origin H) : Geom A.G :=
  (geomIso D.groupIso).symm (H.T.incl (liftOrigin H h e) * D.origin⁻¹)

private theorem translate (h : L.twist = Iso.refl L.group) (z : centre H) (e : Origin H) :
    origin H D h ((originAction H).smul z e) = incl H D z.val * origin H D h e := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective e
  change (geomIso D.groupIso).symm (H.T.incl (z.val * w.val) * D.origin⁻¹) =
    (geomIso D.groupIso).symm (H.T.incl z.val) *
      (geomIso D.groupIso).symm (H.T.incl w.val * D.origin⁻¹)
  rw [map_mul H.T.incl, mul_assoc, map_mul]

private theorem pinned (h : L.twist = Iso.refl L.group) (e : Origin H) (g : Geom A.G) :
    origin H D h e * A.G.affinePointsTarget A.X.twist.hom _ g = g * origin H D h e := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  have hz : H.T.incl z.val ∈ Subgroup.center (Geom L.group) := z.property
  have hc := Subgroup.mem_center_iff.mp hz (geomIso D.groupIso g)
  apply (geomIso D.groupIso).injective
  change (geomIso D.groupIso) ((geomIso D.groupIso).symm (H.T.incl z.val * D.origin⁻¹) *
    A.G.affinePointsTarget A.X.twist.hom _ g) = _
  rw [map_mul, MulEquiv.apply_symm_apply, ← geomAut_apply, D.compatible_apply, trivial_twist h,
    map_mul, origin, MulEquiv.apply_symm_apply]
  change _ = geomIso D.groupIso g * (H.T.incl z.val * D.origin⁻¹)
  rw [mul_assoc, mul_assoc D.origin, inv_mul_cancel_left, ← mul_assoc, ← hc, mul_assoc]

private theorem transport (h : L.twist = Iso.refl L.group) (a : A.Point) (x y : Geom L.group) :
    D.phi (endpoint A.X.twist a.val ((geomIso D.groupIso).symm (x⁻¹ * y⁻¹))) =
      (geomChart L.twist).conj y⁻¹ (D.translate x (geometricPoint a.val)) := by
  change geomIso D.groupIso (endpoint A.X.twist a.val _) * D.origin =
    (y⁻¹)⁻¹ * ((x⁻¹)⁻¹ * (geomIso D.groupIso (geometricPoint a.val) * D.origin) *
      geomAut L.twist x⁻¹) * geomAut L.twist y⁻¹
  rw [endpoint, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, ← geomAut_apply,
    D.compatible_apply, MulEquiv.apply_symm_apply, trivial_twist h, trivial_twist h, trivial_twist h]
  group

private theorem read (h : L.twist = Iso.refl L.group) (a : A.Point) :
    ∃ (r : Pair M.coords) (t : H.T.Points) (e : Origin H) (g : Geom A.G),
      r.classOf = C.phi (chiOrd A.X.group.reductive H D (cls a)) ∧
      M.present t e = r.mu ∧ endpoint A.X.twist a.val g = incl H D t * origin H D h e := by
  obtain ⟨X, hX⟩ := mwPrenormRealization.{0}.2.1 A.X.group.reductive A.X.twist L D a.val (quasi a)
  let assoc : MWAssociationStatement.{0} := mwPrenormRealization.{0}.2.2.choose
  obtain ⟨p, hp⟩ := (assoc H D).1 X
  have hchi : chiOrd A.X.group.reductive H D (cls a) = Quotient.mk (MW.conjugacy H D) p :=
    (((mwPrenormRealization.{0}.2.2.choose_spec L).2 A.X.group.reductive D H).choose_spec.1
      ⟨a.val, quasi a⟩ X hX).trans (MW.parameter_of_associated assoc hp)
  obtain ⟨x, hx, _⟩ := hX
  obtain ⟨y, ⟨t, ht, hm⟩, _⟩ := hp
  refine ⟨C.pair p.val, t, QuotientGroup.mk (1 : centre H),
    (geomIso D.groupIso).symm (x⁻¹ * y⁻¹), ?_, ?_, ?_⟩
  · rw [hchi, C.phi_mk]
  · rw [M.present_mk, C.mu]
    exact (congrArg H.T.conorm (mul_one t)).trans hm
  · apply D.phi_injective
    rw [transport D h a x y, hx, ← ht]
    change H.T.incl t = geomIso D.groupIso ((geomIso D.groupIso).symm (H.T.incl t) *
      (geomIso D.groupIso).symm (H.T.incl 1 * D.origin⁻¹)) * D.origin
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_one, one_mul,
      inv_mul_cancel_right]

/-- Transport the operations and their equations across the single identification
of coordinate structures used in the parameter system. -/
private theorem reindex (P : A.Parameters) {B : Coordinates F} (hs : P.source = B)
    (i : B.T →* Geom A.G) (o : B.E → Geom A.G) (hi : B.theta = 1)
    (ht : ∀ z : B.Z, ∀ e, o (z • e) = i z.val * o e)
    (hp : ∀ e (g : Geom A.G), o e * A.G.affinePointsTarget A.X.twist.hom _ g = g * o e)
    (hr : ∀ O : A.X.space.Class, ∃ (a : A.Point) (r : Pair B) (t : B.T) (e : B.E) (g : Geom A.G),
      A.X.space.orbit a = O.val ∧ r.classOf = cast (congrArg Stab hs) (P.chi O) ∧
      B.present t e = r.mu ∧ endpoint A.X.twist a.val g = i t * o e) : Nonempty (Readout P) := by
  subst B
  exact ⟨⟨i, o, hi, ht, hp, hr⟩⟩

end Frame

open DescentChild.Frame in
theorem frame : FrameStatement := by
  intro F _ _ V A L H D M C h
  obtain ⟨χ, hχ⟩ := injection H D M C
  refine ⟨χ, fun a _ => hχ a, ?_⟩
  intro P hs hP
  apply reindex P hs (incl H D) (origin H D h) (torus_twist H h) (translate H D h) (pinned H D h)
  rintro ⟨_, a, rfl⟩
  obtain ⟨r, t, e, g, hr, ht, he⟩ := read H D M C h a
  refine ⟨a, r, t, e, g, rfl, ?_, ht, he⟩
  rw [hP, hχ]
  exact hr

end Langlands.Stabilization.Descent.DescentChild
