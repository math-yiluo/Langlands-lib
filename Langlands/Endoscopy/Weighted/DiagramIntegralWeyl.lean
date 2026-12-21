import Langlands.Endoscopy.Weighted.DiagramUnramified

/-! # Integral Weyl representatives in the three simply connected groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois.Separable

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The simply connected derived cover with the integral model cutting out
the preimages of the integral subgroups over `F` and its unramified extension. -/
structure DiagramIntegralCover {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) where
  derived : GroupScheme (Spec (CommRingCat.of F))
  sc : GroupScheme (Spec (CommRingCat.of F))
  d : derived ⟶ G
  p : sc ⟶ derived
  cover : IsSimplyConnectedDerivedCover d p
  model : IntegralModel ↥𝒪[F] F sc
  red : IsReductive model.group
  integral : Nonempty (model.Hom M (p ≫ d))
  rational : model.integralPoints = M.integralPoints.comap (rationalPoints.map (p ≫ d))
  unramified : unramifiedUnit model = (unramifiedUnit M).comap
    (sc.affinePointsTarget (p ≫ d) 𝔸) ⊓
      (sc.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}


/-- The fixed torus in the reference coordinates. -/
def DiagramUnramified.referenceFixed (Q : DiagramUnramified O ε) :
    (𝔹).obj Q.torus.W.toGrp ⟶ (𝔹).obj D.T.toGrp :=
  (𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom

/-- Conjugation on the fixed torus by a geometric centralizer element. -/
def DiagramUnramified.normalizesFixed (Q : DiagramUnramified O ε)
    (x : Q.point.twist.D.affinePoints 𝔸) (a : (𝕋).obj Q.torus.W ≅ (𝕋).obj Q.torus.W) : Prop :=
  GeometricLie.ConjugatesTori Ω (T := Q.torus.W) (T₀ := Q.torus.W) Q.torus.a Q.torus.a x a


/-- Geometric Weyl actions before any choice of integral representatives.
The action at the twisted centralizer agrees with the restriction of
the action at the pinned fixed group. -/
structure DiagramWeylMove (Q : DiagramUnramified O ε) where
  w : (𝕋).obj D.T ≅ (𝕋).obj D.T
  action : (𝕋).obj Q.torus.W ≅ (𝕋).obj Q.torus.W
  w' : (𝕋).obj D.U ≅ (𝕋).obj D.U
  fixed : ∃ x : D.C.affinePoints 𝔸,
    let R := (affinePointsTarget D.R.toGrp D.r 𝔸).range
    R.map (MulAut.conj x).toMonoidHom = R ∧
    GeometricLie.ConjugatesTori Ω D.t D.t (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x) w
  centralizer : ∃ x, Q.normalizesFixed x action
  endoscopic : ∃ x : D.H.affinePoints 𝔸, GeometricLie.ConjugatesTori Ω D.u D.u x w'
  restrict : CommGroupScheme.groupHom action.hom ≫ Q.referenceFixed =
    Q.referenceFixed ≫ CommGroupScheme.groupHom w.hom

variable {Q : DiagramUnramified O ε}

/-- Integral lifts of the geometric actions. Both maps to the ambient
simply connected cover lift the indicated inclusions. -/
structure DiagramIntegralWeyl (A : DiagramWeylMove Q)
    (M : DiagramIntegralCover D.M) (N : DiagramIntegralCover Q.point.model) where
  first : D.C ⟶ M.sc
  second : N.sc ⟶ M.sc
  mapFirst : first ≫ M.p ≫ M.d = D.p ≫ D.i ≫ D.incl
  mapSecond : second ≫ M.p ≫ M.d = N.p ≫ N.d ≫ Q.point.twist.i
  n : D.C.affinePoints 𝔸
  a : N.sc.affinePoints 𝔸
  m : D.Hsc.affinePoints 𝔸
  unitN : n ∈ unramifiedUnit D.L
  unitA : a ∈ unramifiedUnit N.model
  unitM : m ∈ unramifiedUnit Q.pair.MH
  actsN : GeometricLie.ConjugatesTori Ω D.t D.t
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n) A.w
  actsA : Q.normalizesFixed (N.sc.affinePointsTarget (N.p ≫ N.d) 𝔸 a) A.action
  actsM : GeometricLie.ConjugatesTori Ω D.u D.u (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 m) A.w'
  integralFirst : (unramifiedUnit D.L).map (D.C.affinePointsTarget first 𝔸) ≤
    unramifiedUnit M.model
  integralSecond : (unramifiedUnit N.model).map (N.sc.affinePointsTarget second 𝔸) ≤
    unramifiedUnit M.model

/-- Integral Weyl lifts for any two choices of cover models. -/
def DiagramIntegralWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (Q : DiagramUnramified O ε),
    Nonempty (DiagramIntegralCover D.M) ∧ Nonempty (DiagramIntegralCover Q.point.model) ∧
    ∀ (A : DiagramWeylMove Q) (M : DiagramIntegralCover D.M)
      (N : DiagramIntegralCover Q.point.model), Nonempty (DiagramIntegralWeyl A M N)


end Langlands.Endoscopy.Weighted
