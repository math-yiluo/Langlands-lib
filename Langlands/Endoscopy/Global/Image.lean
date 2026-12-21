import Langlands.Endoscopy.Global.Setting
import Langlands.Stabilization.Geometric.Descent.Components

/-! # Admissible tori, images of strongly regular points and local relevance -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

namespace Setting

variable (S : Setting F) (v : Place F)

/-- The local quasi-split inner form `G*_v` of the local K-group at `v`. -/
abbrev localStar : Component (AtPlace F v) := (S.twist.localTwist v).star

/-- The local component `G_{v,j}` of the local K-group at `v`. -/
abbrev localComponent (j : (S.G.localGroup v).Index) : Component (AtPlace F v) :=
  (S.G.localGroup v).component j

/-- A point of `G*_v(F_v)` is strongly regular if its full centralizer is a torus. -/
def StronglyRegularAt (p : rationalPoints (S.localStar v).G) : Prop :=
  IsTorus (Descent.fullCentralizer (S.localStar v).reductive p).group

/-- A point `p` of `G*_v(F_v)` and a point `y` of a component `G_{v,j}(F_v)` are stably
conjugate: under every frame of the local quasi-split inner twist, the isomorphism from
`G_{v,j}` to `G*_v` over the algebraic closure carries `y` to a conjugate of `p` in
`G*_v(F̄_v)`. -/
def StablyMatches (p : rationalPoints (S.localStar v).G) (j : (S.G.localGroup v).Index)
    (y : (S.localComponent v j).points) : Prop :=
  let a : barSpec (AtPlace F v) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F v)))) :=
    Over.homMk (barSpec (AtPlace F v)).hom
  ∀ f ∈ (S.twist.localTwist v).frames,
    IsConj (a ≫ p) ((f.ψ none (some j)).toFun (𝟙 _) (a ≫ y))

end Setting

namespace Realization

variable {S : Setting F} {D : S.Datum} (R : Realization D) (v : Place F)

/-- An admissible isomorphism `T' → T` over `F_v` (Langlands–Shelstad (1.3)) from a maximal
torus of `G'_v` onto a maximal torus of `G*_v`: an isomorphism of `F_v`-tori whose dual,
composed with the dual embeddings of the two dual models, is induced by conjugation by an
element of the ambient dual group `Ĝ`. -/
structure AdmissibleTorus where
  source : Choice (AtPlace F v) (R.localGroup v)
  target : Choice (AtPlace F v) (S.localStar v).G
  iso : source.torus ≅ target.torus
  admissible : ∃ x ∈ S.dual, ∀ z : TorusDualPoints target,
    x * (R.localDualModel v).embed source (dualPullback source target
      ((CommGroupScheme.baseChange
        (algebraBaseMap (AtPlace F v) (AlgebraicClosure (AtPlace F v)))).map iso.hom) z) * x⁻¹ =
      (S.localDualModel v).embed target z

variable {R v}

/-- The image `e(t) ∈ G*_v(F_v)` of a point `t` of the source torus. -/
def AdmissibleTorus.point (e : R.AdmissibleTorus v) (t : rationalPoints e.source.torus.toGrp) :
    rationalPoints (S.localStar v).G :=
  rationalPoints.map (CommGroupScheme.groupHom e.iso.hom ≫ e.target.inclusion) t

variable (R v)

/-- A point `y'` of `G'(F_v)` is strongly `G`-regular with image the point `y` of the
component `G_{v,j}(F_v)` (Langlands–Shelstad (1.3)): `y'` lies in the source torus of an
admissible isomorphism, its image in `G*_v(F_v)` is strongly regular, and that image is
stably conjugate to `y` through the inner twist. -/
def IsImage (y' : rationalPoints (R.localGroup v)) (j : (S.G.localGroup v).Index)
    (y : (S.localComponent v j).points) : Prop :=
  ∃ (e : R.AdmissibleTorus v) (t : rationalPoints e.source.torus.toGrp),
    rationalPoints.map e.source.inclusion t = y' ∧ S.StronglyRegularAt v (e.point t) ∧
      S.StablyMatches v (e.point t) j y

/-- Local relevance at `v` (Arthur, *A stable trace formula I*, §4, p. 57): `G'(F_v)` has a
strongly `G`-regular point that is an image of a point of some local component of `G_v`. -/
def IsRelevantAt : Prop :=
  ∃ (y' : rationalPoints (R.localGroup v)) (j : (S.G.localGroup v).Index)
    (y : (S.localComponent v j).points), R.IsImage v y' j y

/-- Relevance at every place. -/
def IsRelevant : Prop := ∀ v, R.IsRelevantAt v

end Realization

end Langlands.Endoscopy.Global
