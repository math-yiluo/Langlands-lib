import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Full centralizers and regularity in a geometric twisted class -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

namespace StableRepresentatives

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Geometric

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G Z B : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A commutative fixed group of an inner automorphism preserving a Borel pair
is exactly the torus of the pair. -/
private theorem torus_of_pair (hG : IsConnectedReductive G)
    (n : rationalPoints G) (b : B ⟶ G) (j : T.toGrp ⟶ G) (hp : IsBorelPair b j)
    (e : B ≅ B) (d : T.toGrp ≅ T.toGrp)
    (hb : b ≫ (G.innerIso n).hom = e.hom ≫ b)
    (hj : j ≫ (G.innerIso n).hom = d.hom ≫ j)
    (i : Z ⟶ G) (hi : (endomorphismFixedSubgroup (G.innerIso n).hom).IsRepresentedBy i)
    [IsCommMonObj Z.X] : IsTorus Z := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨hborel, hmax, f, hf⟩ := hp
  have hjb : SubgroupFunctor.range j ≤ SubgroupFunctor.range b := by
    rw [← hf]
    exact SubgroupFunctor.range_comp_le _ _
  have hn : n ∈ normalizerPoints j := ⟨CommGroupScheme.isoOfGroupIso d, hj⟩
  have hc := (weylBorelSimplyTransitive k G T j hmax B b hborel hjb).2.2 n hn
    (by rw [hb, SubgroupFunctor.range_iso_comp])
  have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    rw [hi.2, range_le_endomorphismFixedSubgroup_iff]
    exact (mem_centralizerPoints j).mp hc
  have hrev : SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
    rw [← maximalTorusCentralizer k G hG T j hmax]
    intro U x hx V a t
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp
      (hle V (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩))
    rw [← hw, ← Category.assoc]
    exact (Commute.all (a ≫ z) w).map ((yonedaGrp.map i).app (Opposite.op V)).hom
  have : IsClosedImmersion j.hom.hom.left := hmax.2.1
  have hrep : (endomorphismFixedSubgroup (G.innerIso n).hom).IsRepresentedBy j :=
    ⟨Over.mono_of_mono_left _, (le_antisymm hle hrev).trans hi.2⟩
  exact IsTorus.of_iso (hi.isoOfIsRepresentedBy hrep) hmax.1

end Geometric

variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J} {p q : rationalPoints J}

local notation "Fbar" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem fixed_baseChange {Z : GroupScheme (Spec (CommRingCat.of F))} {i : Z ⟶ J}
    (hi : (endomorphismFixedSubgroup (adjointAt φ p).hom).IsRepresentedBy i) :
    (endomorphismFixedSubgroup ((bc).mapIso (adjointAt φ p)).hom).IsRepresentedBy
      ((bc).map i) := by
  rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
  exact hi.baseChange _

private theorem adjoint_baseChange (φ : J ≅ J) (p : rationalPoints J) :
    ((bc).mapIso (adjointAt φ p)).hom =
      (adjointAt ((bc).mapIso φ) (baseChangeBasePoint (toAlgebraicClosure F) J p)).hom := by
  rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
  rfl

/-- For a geometrically inner twist, the full centralizer in a regular model is a torus. -/
theorem full_torus (hJ : IsConnectedReductive J) (hφ : GeometricallyInner φ)
    (m : RegularModel φ p) : IsTorus m.Z := by
  obtain ⟨t, ht⟩ := hφ
  have ha : ((bc).mapIso (adjointAt φ p)).hom =
      (((bc).obj J).innerIso (baseChangeBasePoint (toAlgebraicClosure F) J p * t)).hom := by
    rw [adjoint_baseChange, adjointAt, Iso.trans_hom, ht, innerIso_mul_hom]
  obtain ⟨B, T, b, j, hp, e, d, hb, hj⟩ := m.semisimple
  have hi := fixed_baseChange m.represents
  rw [ha] at hb hj hi
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }
  have : IsCommMonObj ((bc).obj m.Z).X :=
    ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj Z).comm
  exact IsTorus.of_baseChange (K := Fbar)
    (torus_of_pair hJ.baseChange_toAlgebraicClosure _ b j hp e d hb hj _ hi)

/-- A geometric transporter intertwines the adjoint automorphisms. -/
private theorem adjoint_square (h : geometricConjugate φ p q) :
    ∃ a : (bc).obj J ≅ (bc).obj J,
      a.hom ≫ ((bc).mapIso (adjointAt φ p)).hom =
        ((bc).mapIso (adjointAt φ q)).hom ≫ a.hom := by
  obtain ⟨x, hx⟩ := h
  refine ⟨((bc).obj J).innerIso x, ?_⟩
  rw [adjoint_baseChange, adjoint_baseChange, adjointAt, adjointAt, Iso.trans_hom,
    Iso.trans_hom, ← Category.assoc, innerIso_hom_comp, Category.assoc, Category.assoc,
    ← innerIso_mul_hom, ← innerIso_mul_hom]
  change x⁻¹ * _ * (x ≫ ((bc).mapIso φ).hom.hom.hom) = _ at hx
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hx
  rw [hx]

private theorem fixed_comap {S : Scheme.{u}} {G : GroupScheme S} (a : G ≅ G)
    (f g : G ⟶ G) (ha : a.hom ≫ f = g ≫ a.hom) :
    SubgroupFunctor.comap a.hom (endomorphismFixedSubgroup f) = endomorphismFixedSubgroup g := by
  refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
  have : IsIso a.hom.hom.hom := (Grp.forget _).map_isIso a.hom
  rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
    Category.assoc, ← Grp.comp_hom_hom, ha, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- Transfer both the geometric Borel pair and the full fixed group.
The latter descends as a torus because it is a torus after base change. -/
theorem regular_of_geometric (hJ : IsConnectedReductive J) (m : RegularModel φ p)
    (hm : IsTorus m.Z) (h : geometricConjugate φ p q) : Nonempty (RegularModel φ q) := by
  obtain ⟨a, ha⟩ := adjoint_square h
  have hs : TwistedSemisimple φ q := by
    have ha' : a.inv ≫ ((bc).mapIso (adjointAt φ q)).hom =
        ((bc).mapIso (adjointAt φ p)).hom ≫ a.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨B, T, b, j, ⟨hb, hj, f, hf⟩, e, d, hbe, hjd⟩ := m.semisimple
    refine ⟨B, T, b ≫ a.inv, j ≫ a.inv,
      ⟨hb.comp_iso a.symm, hj.comp_iso a.symm, f, by rw [← Category.assoc, hf]⟩, e, d, ?_, ?_⟩
    · rw [Category.assoc, ha', ← Category.assoc, hbe, Category.assoc]
    · rw [Category.assoc, ha', ← Category.assoc, hjd, Category.assoc]
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  obtain ⟨Z, i, hi, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt φ q).hom
  have hr := (fixed_baseChange m.represents).comp_iso a.symm
  rw [Iso.symm_inv, fixed_comap _ _ _ ha] at hr
  have hZ : IsTorus Z := IsTorus.of_baseChange (K := Fbar)
    (IsTorus.of_iso ((fixed_baseChange hi).isoOfIsRepresentedBy hr) (hm.baseChange (K := Fbar)))
  have : Smooth Z.X.hom := hZ.smooth
  have : IsClosedImmersion i.hom.hom.left := hclosed
  have : IsAffineHom Z.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have : ConnectedSpace Z.X.left := hZ.connectedSpace
  have : IsOpenImmersion ((Iso.refl Z).hom).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 Z.X.left))
  have : IsClosedImmersion ((Iso.refl Z).hom).hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (𝟙 Z.X.left))
  let e := IdentityComponent.isoOfIsOpenImmersion Z (Iso.refl Z).hom
  exact ⟨{ semisimple := hs, Z := Z, i := i, represents := hi, commutative := hZ.isCommMonObj,
           torus := IsTorus.of_iso e.symm hZ }⟩

end StableRepresentatives
end Langlands.Endoscopy.SimultaneousTransfer
