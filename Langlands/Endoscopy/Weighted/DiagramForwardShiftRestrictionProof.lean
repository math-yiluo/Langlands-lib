import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestriction
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof
import Langlands.Endoscopy.Weighted.LeviCoverRestrictionProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverLattice
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.RepresentedSubgroup

/-! # Restricting a central shift to the elliptic Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Nonstandard
open CentralProjection
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

namespace DiagramForwardShiftRestrictionProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} (D : DiagramShiftData I n) (E : DiagramForwardEllipticFace I r)

/-- The cover preserves the value of every corresponding root. -/
theorem cover_root (i : p.datum.I) (y : p.datum.Y) :
    n.datum.datum.root' (D.index i) (D.coverMap y) = p.datum.datum.root' i y := by
  change n.datum.datum.root' (D.index i) (D.inner (L.C.e (I.inner.symm y))) = _
  rw [D.roots, ← I.ambientRoot, LinearEquiv.apply_symm_apply]

theorem dominant (hD : D.Based) :
    ∀ i ∈ n.datum.simple, 0 ≤ n.datum.datum.root' i (D.coverMap E.ν) := by
  intro i hi
  obtain ⟨j, rfl⟩ := D.index.surjective i
  rw [cover_root]
  exact E.dominant j ((hD.1 j).mpr hi)

local notation "β" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange β

/-- Transporting a torus cocharacter, then including the torus, agrees with
transport in the ambient group. -/
theorem transport_inclusion (N : DiagramPinned F K) (σ : K ≃ₐ[F] K) (y : N.datum.Y) :
    CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F K N.pin.torus σ y) ≫
        N.pin.toSplitPinning.inclusion =
      transportCocharacter β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) N.group
        (CommGroupScheme.groupHom y ≫ N.pin.toSplitPinning.inclusion) :=
  (transportCocharacter_naturality β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
    N.pin.inclusion (CommGroupScheme.groupHom y)).symm

theorem cover_torus (y : p.datum.Y) :
    CommGroupScheme.groupHom (D.coverMap y) ≫ n.pin.toSplitPinning.inclusion =
      (CommGroupScheme.groupHom y ≫ p.pin.toSplitPinning.inclusion) ≫ (B).map D.f := by
  rw [Category.assoc]
  exact (D.torus y).symm

theorem detect (n : DiagramPinned F K) {y z : n.datum.Y}
    (h : CommGroupScheme.groupHom y ≫ n.pin.toSplitPinning.inclusion =
      CommGroupScheme.groupHom z ≫ n.pin.toSplitPinning.inclusion) : y = z := by
  have : Mono n.pin.toSplitPinning.inclusion.hom.hom := n.pin.isMaximalTorus.2.1.mono_overHom
  have hj : (SubgroupFunctor.range n.pin.toSplitPinning.inclusion).IsRepresentedBy
      n.pin.toSplitPinning.inclusion := ⟨this, rfl⟩
  exact congrArg Additive.ofMul (hj.hom_ext h)

theorem galois_cover (σ : K ≃ₐ[F] K) (y : p.datum.Y) :
    cocharacterLattice.galoisRepresentation F K n.pin.torus σ (D.coverMap y) =
      D.coverMap (cocharacterLattice.galoisRepresentation F K p.pin.torus σ y) := by
  apply detect n
  rw [transport_inclusion, cover_torus, transportCocharacter_naturality,
    cover_torus, transport_inclusion]

/-- The defining cocharacter upstairs already comes from the ground field.
Naturality and the torus inclusion detect fixedness downstairs. -/
theorem fixed (hn : n.RationalChamber) (σ : K ≃ₐ[F] K) :
    (pinningStar n.pin σ).val.coweightEquiv (D.coverMap E.ν) = D.coverMap E.ν := by
  rw [← hn]
  change cocharacterLattice.galoisRepresentation F K n.pin.torus σ⁻¹ (D.coverMap E.ν) = _
  rw [galois_cover, ← E.face.lift, cocharacterLattice.galoisRepresentation_baseChange]

variable (J : DiagramStandardFace n s (D.coverMap E.ν))

/-- Equality of the two ground-field cocharacters can be tested after base change. -/
theorem cochar :
    CommGroupScheme.groupHom E.face.cochar ≫ p.pin.inclusion ≫ D.f =
      CommGroupScheme.groupHom J.cochar ≫ n.pin.inclusion := by
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply (B).map_injective
  apply (cancel_epi (Gm.baseChangeIso β).inv).mp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc,
    ← cocharacterLattice.groupHom_baseChange, ← Category.assoc (Gm.baseChangeIso β).inv,
    ← cocharacterLattice.groupHom_baseChange, E.face.lift, J.lift]
  exact D.torus E.ν

/-- The common zero set of the face cocharacter corresponds under the root bijection. -/
theorem indices : ∃ j : r.datum.I ≃ s.datum.I,
    ∀ i, J.index (j i) = D.index (E.face.index i) := by
  have him (i : p.datum.I) : D.index i ∈ Set.range J.index ↔ i ∈ Set.range E.face.index := by
    rw [J.image, E.face.image, Set.mem_ofPred_eq, Set.mem_ofPred_eq, cover_root]
  have ht (i : r.datum.I) := (him (E.face.index i)).mpr ⟨i, rfl⟩
  choose j hj using ht
  have hi : Function.Injective j := by
    intro x y hxy
    apply E.face.index.injective
    apply D.index.injective
    rw [← hj, ← hj, hxy]
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨i, hi⟩ := D.index.surjective (J.index y)
    obtain ⟨x, rfl⟩ := (him i).mp ⟨y, hi.symm⟩
    exact ⟨x, J.index.injective ((hj x).trans hi)⟩
  exact ⟨Equiv.ofBijective j ⟨hi, hs⟩, hj⟩

/-- Coweights carry the inverse transpose action, including on the coroots. -/
theorem act_coroot {A : BasedDatum.{0,0,0}} (u : A.datum.Aut) (i : A.I) :
    u.coweightEquiv.symm (A.datum.coroot i) = A.datum.coroot (u.indexEquiv i) := by
  rw [LinearEquiv.symm_apply_eq]
  change A.datum.coroot i = u.toHom.coweightMap (A.datum.coroot (u.toHom.indexEquiv i))
  rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

/-- Lift the same word of reflections through the root bijection. The permutation
is forced by the intertwining on coroots. -/
theorem weyl (hD : D.Based) : ∃ w : n.datum.datum.weylGroup,
    (∀ i, w.val.indexEquiv (D.index i) = D.index (E.w.val.indexEquiv i)) ∧
    ∀ y, w.val.coweightEquiv.symm (D.coverMap y) = D.coverMap (E.w.val.coweightEquiv.symm y) := by
  obtain ⟨w, hw, h⟩ := DiagramLieCoverLattice.weyl_to_G (A := p.datum) (G := n.datum)
    D.coverMap D.index (cover_root D) hD.2 E.w.property
  refine ⟨⟨w, hw⟩, ?_, h⟩
  intro i
  apply n.datum.datum.coroot.injective
  rw [← act_coroot (A := n.datum), ← hD.2, h, act_coroot (A := p.datum), hD.2]

section Face

variable {ν : n.datum.Y} (P : DiagramStandardFace n s ν)

theorem face_root (i : s.datum.I) (y : s.datum.Y) :
    s.datum.datum.root' i y = n.datum.datum.root' (P.index i) (P.push y) := by
  change s.datum.datum.toLinearMap (s.datum.datum.root i) y = _
  rw [← P.roots, P.pairing]

/-- The character comparison for a standard Levi determines the action on cocharacters. -/
theorem face_star (σ : K ≃ₐ[F] K) (y : s.datum.Y) :
    P.push ((pinningStar s.pin σ).val.coweightEquiv.symm y) =
      (pinningStar n.pin σ).val.coweightEquiv.symm (P.push y) := by
  symm
  rw [LinearEquiv.symm_apply_eq]
  apply n.datum.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change n.datum.datum.toLinearMap χ (P.push y) =
    n.datum.datum.toLinearMap χ ((pinningStar n.pin σ).val.coweightEquiv _)
  rw [← RootPairing.Equiv.toLinearMap_weightEquiv, ← P.pairing, ← P.pairing,
    P.star, RootPairing.Equiv.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]

/-- Every cocharacter central in the ambient group remains central in the Levi. -/
def toCenter : centralLattice n.datum →ₗ[ℤ] centralLattice s.datum :=
  (P.push.symm.toLinearMap.comp (centralLattice n.datum).subtype).codRestrict
    (centralLattice s.datum) (by
      intro z
      have hz := (Submodule.mem_iInf (fun i => LinearMap.ker (n.datum.datum.root' i))
        (x := z.val)).mp z.property
      refine (Submodule.mem_iInf (fun i => LinearMap.ker (s.datum.datum.root' i))).mpr
        fun i => LinearMap.mem_ker.mpr ?_
      change s.datum.datum.root' i (P.push.symm z.val) = 0
      rw [face_root P, LinearEquiv.apply_symm_apply]
      exact LinearMap.mem_ker.mp (hz (P.index i)))

theorem push_center (z : centralLattice n.datum) : P.push (toCenter P z).val = z.val :=
  P.push.apply_symm_apply _

theorem center_star (σ : K ≃ₐ[F] K) (z : centralLattice n.datum) :
    toCenter P (diagramCenterAction n.datum (pinningStar n.pin σ).val z) =
      diagramCenterAction s.datum (pinningStar s.pin σ).val (toCenter P z) := by
  apply Subtype.ext
  apply P.push.injective
  rw [push_center]
  change (pinningStar n.pin σ).val.coweightEquiv.symm z.val =
    P.push ((pinningStar s.pin σ).val.coweightEquiv.symm (toCenter P z).val)
  rw [face_star, push_center]

end Face

variable (w : n.datum.datum.weylGroup)

/-- Transport the ambient comparison by the forward Weyl action, then invert the
identification of the Levi torus with the ambient torus. -/
def inner : g.datum.Y ≃ₗ[ℤ] s.datum.Y :=
  (D.inner.trans w.val.coweightEquiv.symm).trans J.push.symm

theorem push_inner (y : g.datum.Y) :
    J.push (inner D E J w y) = w.val.coweightEquiv.symm (D.inner y) :=
  J.push.apply_symm_apply _

theorem central (z : centralLattice g.datum) :
    (toCenter J (D.center z)).val = inner D E J w z.val := by
  apply J.push.injective
  rw [push_center, push_inner, ← D.central]
  exact (DiagramActionsProof.weyl_central (Q := n.datum) w.property (D.center z).property).symm

theorem roots (hw : ∀ i, w.val.indexEquiv (D.index i) = D.index (E.w.val.indexEquiv i))
    (j : r.datum.I ≃ s.datum.I) (hj : ∀ i, J.index (j i) = D.index (E.face.index i))
    (i : r.datum.I) (y : g.datum.Y) :
    s.datum.datum.root' (j i) (inner D E J w y) = g.datum.datum.root' (E.small.ambient i) y := by
  have he : J.index (j i) = w.val.indexEquiv (D.index (E.w.val.indexEquiv.symm (E.face.index i))) := by
    rw [hw, Equiv.apply_symm_apply, hj]
  rw [face_root J, push_inner, he, RootPairing.Equiv.root'_coweightEquiv, D.roots, E.ambient]

/-- The two cocharacter maps in the square commute before inclusion into the group. -/
theorem lattice_square
    (hw : ∀ y, w.val.coweightEquiv.symm (D.coverMap y) = D.coverMap (E.w.val.coweightEquiv.symm y))
    (y : r.datum.Y) :
    D.coverMap (E.face.push y) = J.push (inner D E J w (L.C.e (E.small.inner.symm y))) := by
  obtain ⟨z, rfl⟩ := E.small.inner.surjective y
  rw [LinearEquiv.symm_apply_apply, E.inner, ← hw, push_inner]
  change w.val.coweightEquiv.symm (D.inner (L.C.e (I.inner.symm (I.inner z)))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem torus (q : r.group ⟶ s.group) (hq : E.face.incl ≫ D.f = q ≫ J.incl)
    (hw : ∀ y, w.val.coweightEquiv.symm (D.coverMap y) = D.coverMap (E.w.val.coweightEquiv.symm y)) :
    IsLeviTorusMap (p := r) (n := s) q
      ((inner D E J w).toLinearMap.comp (L.C.e.comp E.small.inner.symm.toLinearMap)) := by
  intro y
  apply (J.centralizer.baseChange β).hom_ext
  have he : CommGroupScheme.groupHom y ≫ r.pin.toSplitPinning.inclusion ≫ (B).map E.face.incl =
      CommGroupScheme.groupHom (E.face.push y) ≫ p.pin.toSplitPinning.inclusion := E.face.torus y
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← hq, Functor.map_comp,
    ← Category.assoc r.pin.toSplitPinning.inclusion, ← Category.assoc, he,
    ← cover_torus, lattice_square D E J w hw, Category.assoc]
  exact (J.torus _).symm

end DiagramForwardShiftRestrictionProof

open DiagramForwardShiftRestrictionProof

/-- The cover of the elliptic Levi restricts the shift and preserves the
ambient central parameter under the forward Weyl action. -/
theorem diagramForwardShiftRestriction : DiagramForwardShiftRestrictionStatement := by
  intro F K _ _ _ _ _ m a h b g p n r L I D E hD hn
  obtain ⟨s, ⟨J⟩⟩ := diagramStandardLevi n (D.coverMap E.ν) hn (dominant D E hD) (fixed D E hn)
  have hc := cochar D E J
  have hj : (Dynamic.centralizer ((CommGroupScheme.groupHom E.face.cochar ≫ p.pin.inclusion) ≫
      D.f)).IsRepresentedBy J.incl := by
    rw [Category.assoc, hc]
    exact J.centralizer
  obtain ⟨hr, q, ⟨hq, hcov⟩, _⟩ := leviCoverRestriction (p := p) (n := n) (r := r) (s := s)
    D.f D.cover
    _ E.face.incl J.incl E.face.centralizer hj
  obtain ⟨j, hidx⟩ := indices D E J
  obtain ⟨w, hw, hmap⟩ := weyl D E hD
  let small : DiagramShiftData E.small s :=
    { f := q
      cover := hcov
      inner := inner D E J w
      torus := torus D E J w q hq hmap
      index := j
      roots := roots D E J w hw j hidx
      center := (toCenter J).comp D.center
      central := central D E J w
      star := fun σ z => by
        rw [LinearMap.comp_apply, D.star, LinearMap.comp_apply, center_star] }
  exact ⟨s, ⟨⟨J, hc, small, hq, hr, hidx, w, hw, push_inner D E J w,
    fun z => push_center J (D.center z)⟩⟩⟩

end Langlands.Endoscopy.Weighted
