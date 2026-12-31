import Langlands.Endoscopy.Weighted.OrdinaryRootPointMap
import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Reductive.RootDatumHomLattices
import Langlands.GroupScheme.Rational.CrossTorusRootTransport

/-! # Root point maps from the simply connected derived cover -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RootPointMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000

variable {k : Type u} [Field k]
  {G H D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom C.X.hom]

private theorem cocharacter {p : SplitPinning G} {q : SplitPinning H}
    {f : G ⟶ H} {t : p.torus ⟶ q.torus}
    (hs : p.inclusion ≫ f = CommGroupScheme.groupHom t ≫ q.inclusion)
    {ν : cocharacterLattice p.torus} {ν₂ : cocharacterLattice q.torus} (hν : ν ≫ t = ν₂)
    (x : kˣ) : rationalPoints.map f (cocharacterPoint p.inclusion ν x) =
      cocharacterPoint q.inclusion ν₂ x := by
  subst ν₂
  rw [p.cocharacterPoint_eq_map, q.cocharacterPoint_eq_map]
  let u := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm x
  change ((u ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ p.inclusion.hom.hom) ≫ f.hom.hom = _
  have he := congrArg (fun a => a.hom.hom) hs
  simp only [Grp.comp_hom_hom] at he
  rw [Category.assoc, he, ← Category.assoc, Category.assoc u]
  rfl

/-- A compatible homomorphism with an isomorphism of the pinned tori
and a based root datum equivalence. -/
def ofTorusIso {p : SplitPinning G} {q : SplitPinning H} (f : G ⟶ H) (t : p.torus ≅ q.torus)
    (e : p.rootDatum.Equiv q.rootDatum)
    (hs : p.inclusion ≫ f = CommGroupScheme.groupHom t.hom ≫ q.inclusion)
    (hw : ∀ χ, e.weightMap χ = t.inv ≫ χ)
    (hb : ∀ i, i ∈ p.base.support ↔ e.indexEquiv i ∈ q.base.support) :
    RootPointMap p q (RingEquiv.refl k) where
  f := rationalPoints.map f
  e := e.indexEquiv
  simple := hb
  pairing _ _ := e.toHom.pairing
  coroot i x := by
    have hc := e.coroot_coweightMap_apply p.rootDatum q.rootDatum (e.indexEquiv i)
    rw [Equiv.symm_apply_apply, RootDatumHom.coweightMap_apply_of_weightMap p.isRootDatum.1
      q.isRootDatum.1 e.toHom t.inv hw] at hc
    apply cocharacter (p := p) (q := q) hs _ x
    rw [← hc, Category.assoc, t.inv_hom_id, Category.comp_id]
  root i y hy := by
    have hz := RelativeRoot.comp_mem_subgroup_of_transport t f hs (p.rootDatum.root i) hy
    have he : characterLattice.congr t (p.rootDatum.root i) = q.rootDatum.root (e.indexEquiv i) :=
      (hw _).symm.trans (e.root_weightMap_apply p.rootDatum q.rootDatum i)
    rw [he] at hz
    exact hz

/-- Conjugation of the pinned tori matching their chosen bases. -/
theorem exists_conjugation (p q : SplitPinning G) :
    ∃ (g : rationalPoints G) (M : RootPointMap p q (RingEquiv.refl k)),
      ∀ y, M.f y = g * y * g⁻¹ := by
  obtain ⟨g, t, e, hs, hw, hb⟩ := StarActionIndependence.exists_conj_based p q
  refine ⟨g, ofTorusIso (p := p) (q := q) (G.innerIso g).hom t e hs hw hb, fun y => ?_⟩
  change y ≫ (G.innerIso g).hom.hom.hom = _
  rw [comp_innerIso_hom, constantPoint_self]

variable {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}

open private SplitPinning.DerivedCoverPinning.inclusion_comp from
  Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof

/-- Projection on the derived cover pinning preserves coroot values and
carries the cover root subgroups into the ambient ones. -/
def projection (q : p.DerivedCoverPinning d π h) :
    RootPointMap q.pinning p (RingEquiv.refl k) where
  f := rationalPoints.map (π ≫ d)
  e := q.indexEquiv
  simple := q.simple_iff
  pairing i j := by
    change p.rootDatum.toLinearMap (p.rootDatum.root _) (p.rootDatum.coroot _) =
      q.pinning.rootDatum.toLinearMap (q.pinning.rootDatum.root _) (q.pinning.rootDatum.coroot _)
    rw [p.isRootDatum.1, q.pinning.isRootDatum.1, latticePairing_apply, latticePairing_apply,
      ← q.coroot_eq j, Category.assoc, q.root_eq i]
  coroot i x := cocharacter (p := q.pinning) (q := p)
    (SplitPinning.DerivedCoverPinning.inclusion_comp q) (q.coroot_eq i) x
  root i y hy := by
    let X := q.pinning.linkedRootParametrization i
    obtain ⟨a, rfl⟩ := X.exists_xpPoint_eq hy
    have he := SplitPinning.derivedCoverRootEquivariance k G D C p d π h q i X.positive
      X.positive_equivariant
    apply MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion _ _ he _
    apply SubgroupFunctor.mem_range.mpr
    change ∃ z, z ≫ _ = (_ ≫ X.positive.hom.hom) ≫ (π ≫ d).hom.hom
    exact ⟨_, (Category.assoc _ _ _).symm⟩

/-- Any split pinning of the covering group can be used, after one conjugation. -/
theorem exists_projection (q : SplitPinning C) (p : SplitPinning G)
    (d : D ⟶ G) (π : C ⟶ D) (h : IsSimplyConnectedDerivedCover d π) :
    ∃ (g : rationalPoints C) (M : RootPointMap q p (RingEquiv.refl k)),
      ∀ y, M.f y = rationalPoints.map (π ≫ d) (g * y * g⁻¹) := by
  let Q := p.derivedCoverPinning d π h
  obtain ⟨g, M, he⟩ := exists_conjugation q Q.pinning
  refine ⟨g, M.trans (projection Q), fun y => ?_⟩
  exact congrArg (rationalPoints.map (π ≫ d)) (he y)

end Langlands.Endoscopy.Weighted.RootPointMap
