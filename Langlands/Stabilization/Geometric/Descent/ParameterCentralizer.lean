import Langlands.Stabilization.Geometric.Descent.ParameterFixedCoroots
import Langlands.GroupScheme.IntegralModel

/-! # The geometric endoscopic group of the centralizer as a neutral centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.DualRealization

variable {F : Type} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
local notation "K" => AlgebraicClosure F
local notation "b" => algebraBaseMap F K
local notation "GC" => GroupScheme.baseChange (b)
local notation "TC" => CommGroupScheme.baseChange (b)
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI

namespace EllipticPresentation

/-- The original section on the common geometric torus, before applying
 either of the endoscopic torus inclusions. -/
def geometricSection (E : EllipticPresentation x) : rationalPoints ((TC).obj E.choice.torus).toGrp :=
  (baseChangeBasePointsEquiv (b) E.choice.torus.toGrp).symm (toUnit (Over.mk (b)) ≫ E.t)

omit [IsSeparated G.X.hom] in
theorem geometric_centralizer (E : EllipticPresentation x)
    (hi : (G.pointCentralizer x).IsRepresentedBy i) :
    (((GC).obj G).pointCentralizer (rationalPoints.map ((GC).map E.choice.inclusion)
      E.geometricSection)).IsRepresentedBy ((GC).map i) := by
  have he : rationalPoints.map ((GC).map E.choice.inclusion) E.geometricSection =
      (baseChangeBasePointsEquiv (b) G).symm (toUnit (Over.mk (b)) ≫ x) := by
    apply (baseChangeBasePointsEquiv (b) G).injective
    rw [rationalPoints.map_apply, baseChangeBasePointsEquiv_comp, geometricSection,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Category.assoc]
    exact congrArg (fun z => toUnit (Over.mk (b)) ≫ z) E.image
  rw [he, ← pointCentralizer_baseChange]
  exact hi.baseChange (b)

/-- The point test on the original torus recovers the dual-model coroots
 of the represented connected reductive full centralizer. -/
theorem fixed_eq_model (M : DualModel F G L) (N : DualModel F I R)
    [IsAffineHom ((GC).obj G).X.hom]
    {W : Subgroup (characterLattice ((TC).obj E.choice.torus) ≃ₗ[ℤ]
      characterLattice ((TC).obj E.choice.torus))} [Finite W]
    (hg : NormalizerActsIn (T := (TC).obj E.choice.torus) ((GC).map E.choice.inclusion) W)
    (hc : NormalizerActsIn (T := (TC).obj E.choice.torus) ((GC).map (E.toCentralizer hi)) W)
    (hI : IsConnectedReductive I) :
    fixedCoroots (T := (TC).obj E.choice.torus) ((GC).map E.choice.inclusion) E.geometricSection =
      modelCoroots N (E.centralizerChoice hi hI) := by
  obtain ⟨_, _, _, P, hP, _, _⟩ := (M.isDual E.choice).2.2.2.2.1
  obtain ⟨hC, _, _, Q, hQ, _, he⟩ := (N.isDual (E.centralizerChoice hi hI)).2.2.2.2.1
  have := hC.isAffineHom
  refine (hg.fixed_eq E.geometricSection hc hP hQ ?_).trans he
  apply roots_full _ _ ((GC).map i) _ (E.geometric_centralizer hi)
  rw [← CategoryTheory.Functor.map_comp, E.toCentralizer_comp]

end EllipticPresentation

namespace TorusMatch

variable [NumberField F] {A : GaloisEllipticTriple F L} {B : GaloisEllipticTriple F R}
  {s t : centreRep (Elliptic.torusAction E.choice)}

/-- The two matched tori carry the same root datum after taking the
 neutral centralizer on the ambient endoscopic side. The isomorphism fixes
 the specified torus coordinates. -/
theorem centralizer (m : TorusMatch M E.choice A) (n : TorusMatch N (bI) B)
    (hs : Realizes (bI) N s B.toGaloisEllipticDatum)
    (ht : Realizes E.choice M t A.toGaloisEllipticDatum)
    (hz : ∃ z, t = s + (E.descendantInTorus hi hI).hom z) :
    ∃ (hA : IsConnectedReductive ((GC).obj A.H))
      (e : (GC).obj B.H ≅ identityComponent (fullCentralizer hA
        (rationalPoints.map m.inclusion E.geometricSection)).group),
      n.inclusion ≫ e.hom = neutralTorus m.inclusion E.geometricSection hA
        (isSplitTorus_algebraicClosure _ E.choice.isMaximal.1) := by
  obtain ⟨W, hW, hm, hn, hg, hc⟩ := m.common n
  obtain ⟨hG, U, _, P, hP, _, he⟩ := (M.isDual E.choice).2.2.2.2.1
  have := hG.isAffineHom
  have := hm.reductive.isAffineHom
  have hsub : m.coroots ⊆ modelCoroots M E.choice := fun ν hν => ((m.root_iff ht ν).mp hν).1
  have heq := hg.fixed_inter E.geometricSection hm.action ⟨U, P, hP, he⟩ hm.coroot hsub
  rw [EllipticPresentation.fixed_eq_model (E := E) (hi := hi) M N hg hc hI,
    ← m.intersection n hs ht hz] at heq
  have hsplit := isSplitTorus_algebraicClosure _ E.choice.isMaximal.1
  have hd := hm.neutral hsplit E.geometricSection
  rw [heq] at hd
  exact ⟨hm.reductive, hn.iso hsplit hd⟩

/-- The induced morphism to the ambient group is a closed immersion. -/
theorem closed_embedding (m : TorusMatch M E.choice A) (n : TorusMatch N (bI) B)
    (hs : Realizes (bI) N s B.toGaloisEllipticDatum)
    (ht : Realizes E.choice M t A.toGaloisEllipticDatum)
    (hz : ∃ z, t = s + (E.descendantInTorus hi hI).hom z) :
    ∃ j : (GC).obj B.H ⟶ (GC).obj A.H, IsClosedSubgroup j ∧ n.inclusion ≫ j = m.inclusion := by
  obtain ⟨hA, e, he⟩ := m.centralizer n hs ht hz
  let u := rationalPoints.map m.inclusion E.geometricSection
  refine ⟨e.hom ≫ neutralι hA u, (neutralι_closed hA u).iso_comp e, ?_⟩
  rw [← Category.assoc, he]
  exact neutralTorus_comp _ _ _ _

end TorusMatch

end Langlands.Stabilization.Geometric.Descent.Parameter
