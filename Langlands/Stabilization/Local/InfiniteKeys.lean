import Langlands.Stabilization.Local.RealKey
import Langlands.Stabilization.Local.GlobalKeys

/-! # Variation at an infinite place in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.InfiniteKeys

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted FiniteEpsilon FiniteEpsilon.Family SeparatingTests
open scoped Endoscopy.SimultaneousTransfer.PointInstances Endoscopy.GeometricTransfer.RealStable
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe v w v' w' u

section
variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- An isolated index with the required global presentations for its tests. -/
structure Sample (S : Family R V) where
  P : KeySum.SumData S
  T : Finset P.J
  x : P.J
  K : ↥V → Set S.Point
  selection : FiniteKeys.Selection P T x K
  span : ∀ f : S.Test, Values (P.row x) ∅ K f → GlobalKeys.Spanned.{v,w,v',w',u} P.expansion f

namespace Sample
variable (a : Sample.{v,w,v',w',u} S)

abbrev U := a.P.U a.x
abbrev row := a.P.row a.x

/-- Coordinates for the global ambient space, its Levi and the endoscopic
target at the chosen place. The two evaluations use one normalization. -/
structure Reads (z : InfinitePlace F) (X : RealKey.Data) (p : X.Row) (f : X.Test) where
  ambient : rationalPoints (RealKey.ambient X.B X.k).G ≃ₜ* PlaceGroupPoints F G (.inl z)
  levi : rationalPoints X.X.G ≃ₜ* PlaceGroupPoints F M (.inl z)
  target : X.Y.points ≃ₜ* PlaceGroupPoints F (a.P.B a.x).H (.inl z)
  atAmbient : ∀ y, ambient (rationalPoints.mapEquiv (RealKey.ambient X.B X.k).α y) =
    D.placeTwist (.inl z) (ambient y)
  atLevi : ∀ y, levi (rationalPoints.mapEquiv X.X.α y) = E.placeTwist (.inl z) (levi y)
  atTarget : ∀ y, target (rationalPoints.mapEquiv X.Y.θ y) =
    (a.P.B a.x).D.placeTwist (.inl z) (target y)
  inclusion : ∀ y, ambient (X.parabolic.i y) =
    AdelicTwist.localPoints G (.inl z)
      (rationalPoints.map ((GroupScheme.baseChange
        (GaloisPointComparison.baseMap F (Geometric.AtPlace F (.inl z)))).map (R.levi ≫ R.incl))
          ((AdelicTwist.localPoints M (.inl z)).symm (levi y)))
  origin : ambient (X.parabolic.j 1) = AdelicTwist.localPoints G (.inl z)
    (baseChangeBasePoint (GaloisPointComparison.baseMap F (Geometric.AtPlace F (.inl z))) G R.z)
  single : rationalPoints X.X.G →* AdelicGroupPoints F M
  here : ∀ y, AdelicGroupPoints.atPlace F M (.inl z) (single y) = levi y
  away : ∀ l : Place F, l ≠ .inl z → ∀ y, AdelicGroupPoints.atPlace F M l (single y) = 1
  character : ∀ y, (X.X.D.ω y : ℂ) = (E.omega (single y) : ℂ)
  point : target (X.down p).val = (a.P.B a.x).D.regularCoord (.inl z) (a.U.p z)
  scale : ℂˣ
  ordinary : a.U.ordinary z = (scale : ℂ) * X.ordinary p f
  changed : a.U.changed z = (scale : ℂ) * X.changed p f

/-- Only the real test at `z` may affect the balance differently. -/
def AgreeOff (b : Sample.{v,w,v',w',u} S) (z : InfinitePlace F) : Prop :=
  a.P.B a.x = b.P.B b.x ∧ a.row = b.row ∧
  ∀ t, t ≠ z → ∃ c : ℂˣ, b.U.ordinary t = (c : ℂ) * a.U.ordinary t ∧
    b.U.changed t = (c : ℂ) * a.U.changed t

end Sample
end

/-- Two selections at one finite level. The number field and level can
depend on the real point and input. -/
inductive Paired (X : RealKey.Data) (p : X.Row) (f : X.Test) : Prop where
  | intro {F : Type} [Field F] [NumberField F]
      {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
      [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
      {D : AdelicTwist F G} {E : AdelicTwist F M}
      {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}
      (cov : GlobalKeys.Coverage.{v,w,v',w',u} S)
      (a b : Sample.{v,w,v',w',u} S) (z : InfinitePlace F) (g : X.Test)
      (ha : a.Reads z X p g) (hb : b.Reads z X p (g + f)) (same : a.AgreeOff b z)

def rows (X : RealKey.Data) : Set X.Row :=
  {p | (X.R p).reps = ∅ ∨ ∀ f, X.ordinary p f = 0 → Paired.{v,w,v',w',u} X p f}

def Statement : Prop :=
  GlobalKeys.Statement.{v,w,v',w',u} → GlobalKeys.Inputs.{v,w,v',w',u} →
  RealKey.Statement → RealKey.Inputs →
  (∀ X : RealKey.Data, rows.{v,w,v',w',u} X ⊆ X.reached ∧
    (X.Regularity → Dense (rows.{v,w,v',w',u} X) → ∃! s, X.Canonical s)) ∧
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V},
    GlobalKeys.Coverage.{v,w,v',w',u} S →
    ∀ (a : Sample.{v,w,v',w',u} S) (X : InfinitePlace F → RealKey.Data)
      (p : ∀ z, (X z).Row) (f : ∀ z, (X z).Test),
      (∀ z, Nonempty (a.Reads z (X z) (p z) (f z))) →
      (∀ z, (X z).Regularity ∧ Dense (rows.{v,w,v',w',u} (X z))) →
      (∃! s, FiniteKeys.Canonical (S := S) s) ∧
      (∀ z, ∃! t, (X z).Canonical t) ∧
      ∀ (s : S.Multipliers) (t : ∀ z, (X z).base → ℂ), Key s → (∀ z, (X z).Canonical (t z)) →
        (∀ z, a.U.ratio z = t z ((X z).down (p z))) ∧
        (∑ i, value a.row s i) + ∑ z, t z ((X z).down (p z)) = 0

#check Sample.Reads
#check Paired
#check Statement

end Langlands.Stabilization.Local.InfiniteKeys
