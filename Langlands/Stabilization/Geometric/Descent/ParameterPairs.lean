import Langlands.Stabilization.Geometric.Descent.ParameterGalois

/-! # Ambient isomorphisms with a fixed descendant Weyl coset -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.WeylData

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  {W : Type} [Group W] [DistribMulAction W (centreRep (Elliptic.torusAction E.choice))]
  {P : WeylData (E.descendantInTorus hi hI) W} {M : DualModel F G L}
  {r : P.Realization M}

/-- The descendant Weyl transformations admit ambient representatives, and
 the intersection subgroup is cut out by the ambient endoscopic dual. -/
structure Alignment (r : P.Realization M) : Prop where
  lift : ∀ w : W, ∃ g, Represents (a := E.choice) M w g
  inter : P.intersection = innerWeyl M E.choice r.datum W

/-- An ambient outer class having a representative on the torus with
 Galois-fixed coset modulo the connected descendant Weyl group. -/
def HasRationalRepresentative (r : P.Realization M) (q : r.datum.D.Out) : Prop :=
  ∃ w ∈ P.rational, ∃ g : r.datum.D.aut, Represents (a := E.choice) M w g.val ∧
    (g : r.datum.D.Out) = q

namespace Alignment

variable (H : Alignment r) (hG : IsConnectedReductive G)
local notation "T" => centreRep (Elliptic.torusAction E.choice)
local notation "f" => dualCentreMap hI hG i

include H in
theorem iso_iff (u : P.Realization M) {w : W} (hw : w ∈ P.rational)
    {g : ComplexGL L.n} (hg : Represents (a := E.choice) M w g) :
    r.datum.IsIso u.datum g ↔ ∃ z, w • (show T from r.t) =
      (show T from u.t) + (centreInTorus hG E.choice).hom z := by
  rw [r.realizes.iso_iff hG u.realizes hg P.gal (fun σ => P.compatible σ w)]
  exact and_iff_left (fun σ => H.inter ▸ P.le (hw.2 σ))

include H in
/-- Equality in the parameter fibre is exactly isomorphism by such a representative. -/
theorem parameter_eq (u : P.Realization M) :
    P.parameter hG M u = P.parameter hG M r ↔
      ∃ w ∈ P.rational, ∃ g, Represents (a := E.choice) M w g ∧ r.datum.IsIso u.datum g := by
  rw [P.parameter_eq_iff]
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨g, hg⟩ := H.lift w
    exact ⟨w, hw, g, hg, (H.iso_iff hG u hw hg).mpr hz⟩
  · rintro ⟨w, hw, g, hg, he⟩
    exact ⟨w, hw, (H.iso_iff hG u hw hg).mp he⟩

include H in
/-- On the whole central translate of the parameter the displacement is unchanged. -/
theorem aut_iff {w : W} (hw : w ∈ P.rational) {g : ComplexGL L.n}
    (hg : Represents (a := E.choice) M w g) :
    g ∈ r.datum.D.aut ↔ ∃ z, w • P.s = P.s + (E.descendantInTorus hi hI).hom ((f).hom z) := by
  rw [show g ∈ r.datum.D.aut ↔ r.datum.IsIso r.datum g from Iff.rfl, H.iso_iff hG r hw hg]
  obtain ⟨b, hb⟩ := r.fibre
  have he : (show T from r.t) = P.s + (E.descendantInTorus hi hI).hom b := hb
  rw [he, smul_add, P.fixes]
  apply exists_congr
  intro z
  rw [EllipticPresentation.descendantInTorus_comp, add_right_comm, add_left_inj]

include H in
theorem exists_aut (w : (P.shift f).ker) :
    ∃ g : r.datum.D.aut, Represents (a := E.choice) M w.val.val g.val := by
  obtain ⟨g, hg⟩ := H.lift w.val.val
  exact ⟨⟨g, (H.aut_iff hG w.val.property.1 hg).mpr ((P.mem_kernel f w.val).mp w.property)⟩, hg⟩

private theorem same_class {w : W} {g k : r.datum.D.aut}
    (hg : Represents (a := E.choice) M w g.val) (hk : Represents (a := E.choice) M w k.val) :
    (g : r.datum.D.Out) = (k : r.datum.D.Out) := by
  rw [QuotientGroup.eq]
  change g.val⁻¹ * k.val ∈ r.datum.D.outKernel
  rw [r.realizes.outKernel_iff (r.datum.D.aut.mul_mem (r.datum.D.aut.inv_mem g.property) k.property),
    ← r.realizes.inner_iff (hg.inv.mul hk), inv_mul_cancel]
  exact Subgroup.one_mem _

/-- Send representatives with displacement in the ambient centre to their
 outer automorphism class in the ambient datum. -/
def outer (H : Alignment r) : (P.shift f).ker →* r.datum.D.Out where
  toFun w := ((H.exists_aut hG w).choose : r.datum.D.Out)
  map_one' := by
    have he : Represents (a := E.choice) M (1 : W) 1 := ⟨L.dual.one_mem, by simp⟩
    exact same_class (r := r) (k := 1) (H.exists_aut hG 1).choose_spec he
  map_mul' w v := by
    change ((H.exists_aut hG (w * v)).choose : r.datum.D.Out) =
      ((H.exists_aut hG w).choose : r.datum.D.Out) * ((H.exists_aut hG v).choose : r.datum.D.Out)
    rw [← QuotientGroup.mk_mul]
    exact same_class (r := r) (H.exists_aut hG (w * v)).choose_spec
      ((H.exists_aut hG w).choose_spec.mul (H.exists_aut hG v).choose_spec)

theorem kernel : (H.outer hG).ker = P.inner.subgroupOf (P.shift f).ker := by
  ext w
  let g := (H.exists_aut hG w).choose
  change (g : r.datum.D.Out) = 1 ↔ w.val.val ∈ P.intersection
  rw [QuotientGroup.eq_one_iff]
  change g.val ∈ r.datum.D.outKernel ↔ _
  rw [r.realizes.outKernel_iff g.property, H.inter,
    r.realizes.inner_iff (H.exists_aut hG w).choose_spec]

theorem mem_range (q : r.datum.D.Out) :
    q ∈ (H.outer hG).range ↔ HasRationalRepresentative r q := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.val.val, w.val.property.1, (H.exists_aut hG w).choose,
      (H.exists_aut hG w).choose_spec, rfl⟩
  · rintro ⟨w, hw, g, hg, rfl⟩
    obtain ⟨z, hz⟩ := (H.aut_iff hG hw hg).mp g.property
    let v : P.representatives := ⟨w, hw, (f).hom z, hz⟩
    let u : (P.shift f).ker := ⟨v, (P.mem_kernel f v).mpr ⟨z, hz⟩⟩
    exact ⟨u, same_class (r := r) (H.exists_aut hG u).choose_spec hg⟩

/-- The middle quotient in the order calculation, expressed as a subset
 of the actual ambient outer automorphism group. -/
def pairEquiv (H : Alignment r) :
    P.pairOuter f ≃ {q : r.datum.D.Out // HasRationalRepresentative r q} :=
  (Subgroup.quotientEquivOfEq (H.kernel hG).symm).trans
    ((QuotientGroup.quotientKerEquivRange (H.outer hG)).toEquiv.trans
      (Equiv.subtypeEquivRight (H.mem_range hG)))

end Alignment

end Langlands.Stabilization.Geometric.Descent.Parameter.WeylData
