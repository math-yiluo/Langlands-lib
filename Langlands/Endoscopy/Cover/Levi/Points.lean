import Langlands.Endoscopy.Cover.DoubleCover
import Langlands.Endoscopy.Cover.QuasiSplit
import Langlands.GroupTheory.ExtensionPullback

/-! # The pullback double cover on rational points of a twisted Levi -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupTheory
open scoped _root_.CategoryTheory.MonObj

universe u v w

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The map on rational points of a morphism to a commutative group scheme,
applied to the abelianization of the Levi. -/
def leviQuotient (q : M ⟶ T.toGrp) : ReductivePoints F M →* Lie.AffinePoints T.toGrp F :=
  M.affinePointsTarget q (CommAlgCat.of F F)

/-- The map on rational points used for a maximal torus of the Levi. -/
def leviInclusion (j : S.toGrp ⟶ M) : Lie.AffinePoints S.toGrp F →* ReductivePoints F M :=
  GroupScheme.affinePointsTarget S.toGrp j (CommAlgCat.of F F)

namespace CoverDatum

variable {K : Type u} [Field K] [Algebra F K] {R : Type v} [Finite R]
  (D : CoverDatum F K T R) (q : M ⟶ T.toGrp)

/-- Kaletha, Definition 6.4.1(1). For the Levi, `T` is its abelianization and
`D` carries the signed orbit labels. The base point is the second coordinate. -/
abbrev LeviCover := Pullback D.projection (leviQuotient q)

/-- Forget the point of the Levi. -/
def leviToTorus : D.LeviCover q →* D.DoubleCover :=
  pullbackFst D.projection (leviQuotient q)

/-- Forget the lift of the abelianized point. -/
def leviProjection : D.LeviCover q →* ReductivePoints F M :=
  pullbackSnd D.projection (leviQuotient q)

/-- The same sign as in the torus cover. -/
def leviInl : rootsOfUnity 2 ℂ →* D.LeviCover q :=
  pullbackLift D.projection (leviQuotient q) D.inl 1 (MonoidHom.ext fun _ =>
    (map_one D.forgetLift).trans (map_one (leviQuotient q)).symm)

/-- Canonical lift over the kernel, with trivial first coordinate. -/
def leviKerLift : (leviQuotient q).ker →* D.LeviCover q :=
  pullbackKerLift D.projection (leviQuotient q)

variable {I : Type w} [Finite I] (C : CoverDatum F K S I) (j : S.toGrp ⟶ M)

/-- The map in Lemma 6.4.2 induced by the lift `g` to the abelianized cover.
Here `C` is used for the complementary roots. -/
def leviLift (g : C.DoubleCover →* D.DoubleCover)
    (h : D.projection.comp g = (leviQuotient q).comp ((leviInclusion j).comp C.projection)) :
    C.DoubleCover →* D.LeviCover q :=
  pullbackLift D.projection (leviQuotient q) g ((leviInclusion j).comp C.projection) h

end CoverDatum

end Langlands.Endoscopy.Cover
