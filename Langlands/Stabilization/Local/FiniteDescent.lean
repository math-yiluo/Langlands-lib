import Langlands.Stabilization.Local.FiniteIsolation
import Langlands.Stabilization.Descent.GeometricRearrangement

/-! # The finite-place terms in the descent of MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteDescent

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family
open Langlands.Stabilization.Descent
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

/-- Invariant minus endoscopic is the negative of the epsilon convention. -/
def scalar (w : LeviWeylOrbit) : ℂ := -(w.denominator : ℂ)⁻¹

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- The strongly regular local rows of one term in the splitting formula. -/
structure Row (S : Family R V) where
  N : ∀ i : ↥V, SourceSpace (FiniteCompletion F i.val)
  B : ∀ i, SourceLevi (S.A i).ambient.X (N i)
  C : ∀ i, ComparisonInputs (S.A i).t (B i)
  p : ∀ i, (B i).L.regular

namespace Row

variable (d : Row S)

def ordinary (f : S.Test) (i : ↥V) : ℂ :=
  (d.N i).tests.eval (d.p i).val ((d.B i).constant S.laws (f i).val)

def difference (f : S.Test) (i : ↥V) : ℂ :=
  (d.C i).invariant.integral ((d.N i).tests.eval (d.p i).val) (f i).val -
    (d.C i).E.integral (d.C i).stable ((d.N i).tests.eval (d.p i).val) (f i).val

def term (f : S.Test) (i : ↥V) : ℂ :=
  d.difference f i * ∏ j ∈ Finset.univ.erase i, d.ordinary f j

def misses (i : ↥V) : Prop :=
  ¬ ∃ g, ∀ m, (rationalTwist (S.A i).ambient.X.α).conj g ((S.A i).L.L.chart.j m) ∈
    Set.range (d.B i).L.chart.j

def discarded (f : S.Test) (i j : ↥V) : Prop :=
  (d.misses i ∧ d.misses j) ∨ ∀ k, Agrees (d.C k) (f k).val

end Row

/-- Localization of a rational strongly regular class in the selected Levi. -/
structure Class (S : Family R V) where
  point : Regular E.theta.asIso
  p : ∀ i, (S.A i).L.L.regular
  base : ∀ i, rationalPoints.map (S.A i).levi.iso.hom (p i).val.val =
    baseChangeBasePoint (Spec.algebraMap F (FiniteCompletion F i.val)) M point.val

def Class.row (d : Class S) : Row S :=
  ⟨fun i => (S.A i).levi.X, fun i => (S.A i).L, S.C, d.p⟩

/-- The normalized orbital evaluation of an almost compact tensor. -/
def Class.orbital (d : Class S) : S.Target →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (↥V) ℂ).compLinearMap
    fun i => (sourceChart (S.A i).levi.X).almost.eval (d.p i).val)

/-- The realization clause of the nonarchimedean local map, with the
semisimple parameters of the Levi and the given exceptional set. -/
def Realized (S : Family R V) : Prop :=
  ∀ i, ∃ (Y : Type) (_ : TopologicalSpace Y) (A : Twisted.Coordinates (S.A i).levi.X Y)
    (θ : (S.A i).ambient.X.tests.Q →ₗ[ℂ] (sourceChart (S.A i).levi.X).almost.Q),
    Epsilon.Realizes (Twisted.chart (S.A i).levi.X) (S.A i).ambient.X.tests A.index
      (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value) (S.A i).L.L.regular
      (S.C i).invariant.integral ((S.C i).E.integral (S.C i).stable) A.param θ
      (Twisted.epsilon (S.C i) (S.B i))

/-- Regular finite-place part of X.7.2 (2), including the Weyl orbit
weight when the value is transported unchanged around the orbit. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V),
    Realized S → ∀ (f : S.Test), Applicable S f →
    (∃ i j, i ≠ j ∧ CuspidalAt S f i ∧ CuspidalAt S f j ∧
      ∀ d : Row S, d.discarded f i j → ∀ k, d.term f k = 0) ∧
    (∀ (d : Class S) i, d.row.term f i =
      -d.orbital (S.h i (PiTensorProduct.tprod ℂ f))) ∧
    ∀ (U : Finset ↥V), (∀ i ∉ U, Agrees (S.C i) (f i).val) →
    ∀ (w : LeviWeylOrbit), scalar w ≠ 0 ∧
    ∀ {J : Type} (T : Finset J) (d : J → Class S) (b : J → ℂ),
      w.total (fun _ => ∑ j ∈ T, b j * ∑ i ∈ U, (d j).row.term f i) =
        scalar w * ∑ j ∈ T, b j * (d j).orbital (S.total (PiTensorProduct.tprod ℂ f))

end Langlands.Stabilization.Local.FiniteDescent
