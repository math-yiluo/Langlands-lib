import Langlands.Stabilization.Local.FiniteDescent
import Langlands.Stabilization.Local.RealInsertion
import Langlands.Stabilization.Spectral.AdelicStability

/-! # Regular orbital evaluation of the mixed insertion in MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.MixedDescent

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family Langlands.Stabilization.Local.Archimedean WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- Real charts, including real presentations at complex places. -/
structure Infinity (E : AdelicTwist F M) where
  X : InfinitePlace F → RealLevi
  iso : ∀ v, rationalPoints (X v).G ≃ₜ* PlaceGroupPoints F M (.inl v)
  twist : ∀ v x, iso v (rationalPoints.mapEquiv (X v).α x) = E.placeTwist (.inl v) (iso v x)
  single : ∀ v, rationalPoints (X v).G →* AdelicGroupPoints F M
  here : ∀ v x, AdelicGroupPoints.atPlace F M (.inl v) (single v x) = iso v x
  away : ∀ v (u : Place F), u ≠ .inl v → ∀ x, AdelicGroupPoints.atPlace F M u (single v x) = 1
  character : ∀ v x, ((X v).D.ω x : ℂ) = (E.omega (single v x) : ℂ)
  B : InfinitePlace F → RealInsertion.System
  Y : ∀ v, RealInsertion.Component (B v) (X v)
  constant : ∀ v, (B v).C.Q →ₗ[ℂ] (X v).tests.Q
  j : ∀ v, (X v).tests.Q →ₗ[ℂ] (X v).Iac
  inc : ∀ v, (X v).Includes (j v)

namespace Infinity
variable (A : Infinity E)

abbrev Test := ∀ v, (A.B v).C.Q
abbrev Target := ⨂[ℂ] v, (A.X v).Iac
abbrev Forms := ∀ v, Regular (A.X v).α → (A.X v).Iac →ₗ[ℂ] ℂ

def Evaluates (ev : A.Forms) : Prop := ∀ v, RealInsertion.Computes (A.X v) (ev v)

def Links : Prop := ∀ v, (A.B v).Links ∧ RealInsertion.Density (A.X v)

def constants (g : A.Test) : A.Target :=
  PiTensorProduct.tprod ℂ fun v => A.j v (A.constant v (g v))

def change (g : A.Test) (v : InfinitePlace F) : A.Target :=
  PiTensorProduct.tprod ℂ fun w =>
    if w = v then (A.Y w).epsilon (g w) else A.j w (A.constant w (g w))

/-- The tensor on the Levi with one changed place, summed over both kinds of places. -/
def h (f : S.Test) (g : A.Test) : S.Target ⊗[ℂ] A.Target :=
  S.total (PiTensorProduct.tprod ℂ f) ⊗ₜ[ℂ] A.constants g +
    S.constants (PiTensorProduct.tprod ℂ f) ⊗ₜ[ℂ] (∑ v, A.change g v)

end Infinity

/-- A rational regular point, with compatible coordinates and a transfer decomposition
at each infinite place. -/
structure Class (S : Family R V) (A : Infinity E) where
  fin : FiniteDescent.Class S
  p : ∀ v, Regular (A.X v).α
  base : ∀ v, A.iso v (p v).val = AdelicTwist.localPoints M (.inl v)
    (baseChangeBasePoint (GaloisPointComparison.baseMap F (Geometric.AtPlace F (.inl v))) M fin.point.val)
  reg : ∀ v, p v ∈ (A.Y v).regular
  d : ∀ v, (A.B v).Decomposition
  dec : ∀ v, (A.B v).T (d v) = (A.Y v).point (p v)

namespace Class
variable {A : Infinity E} (c : Class S A)

def ordinary (g : A.Test) (v : InfinitePlace F) : ℂ :=
  (A.X v).tests.eval (c.p v) (A.constant v (g v))

def difference (g : A.Test) (v : InfinitePlace F) : ℂ :=
  (A.B v).S.ordinary ((A.Y v).point (c.p v)) (g v) - (A.B v).endoscopic (c.d v) (g v)

def arch (ev : A.Forms) : A.Target →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (InfinitePlace F) ℂ).compLinearMap
    fun v => ev v (c.p v))

def orbital (ev : A.Forms) : S.Target ⊗[ℂ] A.Target →ₗ[ℂ] ℂ :=
  TensorProduct.lift (c.fin.orbital.smulRight (c.arch ev))

/-- X.7.2 (2), separated according to the position of the weighted row. -/
def split (f : S.Test) (g : A.Test) (U : Finset ↥V) (W : Finset (InfinitePlace F)) : ℂ :=
  (∑ i ∈ U, c.fin.row.term f i) * (∏ v, c.ordinary g v) +
    (∏ i, c.fin.row.ordinary f i) *
      ∑ v ∈ W, c.difference g v * ∏ w ∈ Finset.univ.erase v, c.ordinary g w

end Class

/-- The mixed form of the regular comparison at the selected Levi. -/
def Statement : Prop :=
  FiniteDescent.Statement → RealInsertion.Statement →
  RealGeometricComparisonStatement.{0,0,0,0,0,0,0,0,0,0} → RealIntegralLinkStatement →
  LinkExpansion.RegroupStatement.{0,0,0,0,0} → RealInvariantQuotientStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V) (A : Infinity E),
    FiniteDescent.Realized S → A.Links → (∃! ev, A.Evaluates ev) ∧
    ∀ ev, A.Evaluates ev → ∀ (f : S.Test), Applicable S f → ∀ (g : A.Test) (c : Class S A)
      (U : Finset ↥V) (W : Finset (InfinitePlace F)),
      (∀ i ∉ U, Agrees (S.C i) (f i).val) → (∀ v ∉ W, c.difference g v = 0) →
      c.split f g U W = -c.orbital ev (A.h (S := S) f g)

#check Infinity.h
#check Class.orbital
#check Statement

end Langlands.Stabilization.Local.MixedDescent
