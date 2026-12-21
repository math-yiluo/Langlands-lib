import Langlands.Endoscopy.Weighted.DiagramIntegralWeyl
import Langlands.GroupScheme.Reductive.Pinning

/-! # Transporting a centralizer Weyl element to the reference torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The geometric reference torus belongs to a pinning preserved by the twist. -/
def DiagramReference.HasPinning (D : DiagramReference F) : Prop :=
  letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  letI : IsAffineHom ((𝔹).obj D.G).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd D.G.X.hom (algebraBaseMap F Ω)))
  ∃ (p : SplitPinning ((𝔹).obj D.G)) (θ : p.Iso p)
    (c : (𝕋).obj D.T ≅ p.torus),
    θ.groupIso = (𝔹).mapIso D.θ.asIso ∧
    CommGroupScheme.groupHom c.hom ≫ p.inclusion = (𝔹).map D.t

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- Image of a centralizer point in reference position, by conjugation with `g₀`. -/
def DiagramUnramified.inReference (Q : DiagramUnramified O ε)
    (x : Q.point.twist.D.affinePoints 𝔸) : D.G.affinePoints 𝔸 :=
  MulAut.conj (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀)
    (Q.point.twist.D.affinePointsTarget Q.point.twist.i 𝔸 x)

/-- A geometric Weyl action of the twisted centralizer extends to the full
reference torus by the same point in reference position. It admits a lift
in the simply connected derived cover of the pinned fixed group. -/
def DiagramWeylMoveStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (Q : DiagramUnramified O ε), D.HasPinning →
    let K := CommAlgCat.of F (SeparableClosure F)
    let T := CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
    ∀ (x : Q.point.twist.D.affinePoints K) (a : T.obj Q.torus.W ≅ T.obj Q.torus.W)
      (b : T.obj D.U ≅ T.obj D.U), Q.normalizesFixed x a →
    (∃ y : D.H.affinePoints K, GeometricLie.ConjugatesTori (SeparableClosure F) D.u D.u y b) →
    ∃ A : DiagramWeylMove Q, A.action = a ∧ A.w' = b ∧
      GeometricLie.ConjugatesTori (SeparableClosure F) D.t D.t (Q.inReference x) A.w


end Langlands.Endoscopy.Weighted
