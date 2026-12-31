import Langlands.Stabilization.Geometric.Descent.ParameterComponentMap

/-! # The neutral kernel in the geometric component calculation -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair

open GroupScheme GroupScheme.IdentityComponent GroupScheme.AlgebraicFundamentalGroup
open Singular Coefficient Elliptic Elliptic.KottwitzBoundaryProof Elliptic.DualRealization

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
  {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (c : MatchedPair M h)
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI
local notation "W" => matrixWeyl N (bI)

/-- A torus action in the identity component comes from the lower
 endoscopic group, by the torus-compatible centralizer isomorphism. -/
theorem neutral_iff (d : (TC).obj E.choice.torus ≅ (TC).obj E.choice.torus) :
    ComponentAction c.geometricCentralizer.hom c.above.inclusion 1 d ↔ c.below.Induced d := by
  obtain ⟨hA, e, he⟩ := c.above.centralizer c.below h c.realizes c.fibre
  let u := rationalPoints.map c.above.inclusion E.geometricSection
  have hj : c.below.inclusion ≫ e.hom ≫ neutralι hA u = c.above.inclusion := by
    rw [← Category.assoc, he]
    exact neutralTorus_comp _ _ _ _
  rw [ComponentAction.neutral]
  constructor
  · rintro ⟨y, hy⟩
    have hn := normalizes_of_comp (neutralι_closed hA u).mono_overHom
      ((Category.assoc _ _ _).trans hj) (x := y) hy
    have hm := hn.comp e.inv
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hm
    exact ⟨_, hm⟩
  · rintro ⟨y, hy⟩
    have hn : IsNormalizingPoint c.below.inclusion y d := hy
    have hm := hn.comp (e.hom ≫ neutralι hA u)
    rw [hj] at hm
    refine ⟨rationalPoints.map e.hom y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc] at hm
    exact hm

theorem matches_one_iff (w : W) : c.MatchesComponent w 1 ↔ w ∈ c.weyl.connected := by
  constructor
  · rintro ⟨d, hw, hd⟩
    exact (ActsOnTorus.inner_iff c.below hw).mpr ((c.neutral_iff d).mp hd)
  · intro hw
    obtain ⟨d, hd⟩ := ActsOnTorus.exists_aut N w
    exact ⟨d, hd, (c.neutral_iff d).mpr ((ActsOnTorus.inner_iff c.below hd).mp hw)⟩

variable (hG : IsConnectedReductive G)

theorem componentMap_eq_one (w : c.intersection) :
    c.componentMap hG w = 1 ↔ w.val ∈ c.weyl.connected := by
  rw [← c.matches_one_iff]
  exact ⟨fun he => he ▸ c.componentMap_spec hG w, c.matches_unique (c.componentMap_spec hG w)⟩

theorem componentMap_ker : (c.componentMap hG).ker = c.weyl.connected.subgroupOf c.intersection := by
  ext w
  exact c.componentMap_eq_one hG w

theorem componentMap_eq_iff (v w : c.intersection) :
    c.componentMap hG v = c.componentMap hG w ↔ v.val⁻¹ * w.val ∈ c.weyl.connected := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, c.componentMap_eq_one]
  rfl

include hG in
theorem intersection_normalizes : c.intersection ≤ Subgroup.normalizer c.weyl.connected := by
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer
    (show c.weyl.connected ≤ c.intersection from c.le)).mp
  rw [← c.componentMap_ker hG]
  infer_instance

/-- All geometric components as Weyl cosets, before taking fixed points.
 The source is written as a space of left cosets. -/
def componentEquiv : (c.intersection ⧸ c.weyl.connected.subgroupOf c.intersection) ≃
    c.geometricComponents :=
  (Subgroup.quotientEquivOfEq (c.componentMap_ker hG).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (c.componentMap_surjective hG)).toEquiv

theorem componentEquiv_mk (w : c.intersection) : c.componentEquiv hG (QuotientGroup.mk w) =
    c.componentMap hG w := rfl

end Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair
