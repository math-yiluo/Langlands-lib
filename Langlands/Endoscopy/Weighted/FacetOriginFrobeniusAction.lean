import Langlands.Endoscopy.Weighted.FacetGeometricGrading

/-! # The twisted Frobenius homomorphism on geometric points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

/-- The action of a geometric automorphism on points as a group homomorphism. -/
def SplitChart.autPointsHom (S : SplitChart R k) (α : CategoryTheory.Aut (extG S.G)) :
    GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G :=
  let e := Lie.affineBaseChangeEquiv k kbar S.G kbar
  e.toMonoidHom.comp (((extG S.G).affinePointsTarget α.asIso.hom (CommAlgCat.of kbar kbar)).comp
    e.symm.toMonoidHom)

theorem SplitChart.autPointsHom_apply (S : SplitChart R k) (α : CategoryTheory.Aut (extG S.G))
    (g : GeometricLie.Points kbar S.G) : S.autPointsHom α g = S.autPoints α g := rfl

variable [Finite k] {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W}

/-- Arithmetic Frobenius followed by the inner and pinned factors of the twist. -/
def GeometricGrading.twistedFrobeniusHom (Γ : GeometricGrading t v w) :
    GeometricLie.Points kbar Γ.S.G →* GeometricLie.Points kbar Γ.S.G :=
  (Γ.S.autPointsHom (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist)).comp
    ((MulAut.conj Γ.conj).toMonoidHom.comp
      (Lie.affineMap Γ.S.G (arithmeticFrobenius k).toAlgHom))

theorem GeometricGrading.twistedFrobeniusHom_apply (Γ : GeometricGrading t v w)
    (g : GeometricLie.Points kbar Γ.S.G) :
    Γ.twistedFrobeniusHom g = Γ.twistPoints (arithmeticFrobenius k • g) := rfl

end Langlands.Endoscopy.Weighted.Facet
