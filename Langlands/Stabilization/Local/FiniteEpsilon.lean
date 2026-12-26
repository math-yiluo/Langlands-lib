import Langlands.Stabilization.Local.AdelicInduction
import Langlands.Stabilization.Local.PadicDensity
import Langlands.Stabilization.Local.TwistedMap
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # The finite factors of the epsilon tensor of MW X.7.1–2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteEpsilon

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)}

/-- Weighted comparisons in local charts of a common rational twisted Levi. -/
structure Family (R : ProperLeviMap D E) (V : Finset (FinitePlace F)) where
  A : ∀ i : ↥V, AtLevi R i.val
  C : ∀ i, ComparisonInputs (A i).t (A i).L
  Z : ↥V → Type
  [topology : ∀ i, TopologicalSpace (Z i)]
  [hausdorff : ∀ i, T2Space (Z i)]
  [zeroDim : ∀ i, ZeroDimensionalSpace (Z i)]
  B : ∀ i, Twisted.Coordinates (A i).ambient.X (Z i)
  separates : ∀ i, Twisted.Special (A i).t →
    Twisted.SeparatesTheta (A i).ambient.X (B i).P.value
  laws : DescentLaws.{0}

attribute [instance] Family.topology Family.hausdorff Family.zeroDim

namespace Family
variable (S : Family R V)

abbrev allowed (i : ↥V) := Twisted.tests (S.A i).t (S.B i).P.value
abbrev Test := ∀ i : ↥V, ↥(S.allowed i)
abbrev Source := ⨂[ℂ] i : ↥V, ↥(S.allowed i)
abbrev Target := ⨂[ℂ] i : ↥V, (sourceChart (S.A i).levi.X).almost.Q

/-- The compact constant term viewed in the almost compact quotient. -/
def compact (i : ↥V) : S.allowed i →ₗ[ℂ] (sourceChart (S.A i).levi.X).almost.Q :=
  (sourceChart (S.A i).levi.X).ofCompact.comp
    (((S.A i).L.constant S.laws).comp (S.allowed i).subtype)

/-- At the distinguished place use the actual map of VIII.4.4. -/
def h (i : ↥V) : S.Source →ₗ[ℂ] S.Target :=
  PiTensorProduct.map fun j : ↥V =>
    if j = i then Twisted.epsilon (S.C j) (S.B j) else S.compact j

def total : S.Source →ₗ[ℂ] S.Target := ∑ i, S.h i

/-- The finite factor when the distinguished place is infinite. -/
def constants : S.Source →ₗ[ℂ] S.Target := PiTensorProduct.map S.compact

/-- One auxiliary row at every finite place of the level. -/
structure Point where
  e : ∀ i, (S.C i).E.Idx
  p : ∀ i, ((S.C i).E.levi (e i)).pair.N.rows ((S.C i).E.levi (e i)).Y.E

variable {S}

def transfer (d : S.Point) : S.Target →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (↥V) ℂ).compLinearMap
    fun i => almostAuxiliaryValue ((S.C i).E.levi (d.e i)).pair (d.p i))

def c (d : S.Point) (i : ↥V) : S.allowed i →ₗ[ℂ] ℂ :=
  constantRow (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value) S.laws
    (S.A i).L ((S.C i).E.levi (d.e i)).pair (d.p i)

def defect (d : S.Point) (i : ↥V) : S.allowed i →ₗ[ℂ] ℂ :=
  epsilonRow (S.C i) (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value)
    ((S.C i).E.levi (d.e i)).pair (d.p i)

abbrev Multipliers (S : Family R V) := ∀ i, Factors (S.C i)

def Key (s : S.Multipliers) : Prop :=
  ∀ i, Multiplies (S.C i) (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value) S.laws (s i)

def value (d : S.Point) (s : S.Multipliers) (i : ↥V) : ℂ :=
  s i (d.e i) (downstairs ((S.C i).E.levi (d.e i)).pair (d.p i))

end Family

open Family

/-- Transfer of each summand on pure tensors and the multiplier formula
on the entire algebraic tensor product. -/
def Statement : Prop :=
  AlmostAuxiliaryRestriction.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V) (d : S.Point),
    (∀ f : S.Test, transfer d (S.constants (PiTensorProduct.tprod ℂ f)) = ∏ i, c d i (f i)) ∧
    (∀ (i : ↥V) (f : S.Test), transfer d (S.h i (PiTensorProduct.tprod ℂ f)) =
      defect d i (f i) * ∏ j ∈ Finset.univ.erase i, c d j (f j)) ∧
    ∀ s : S.Multipliers, Key s →
      (∀ (i : ↥V) (x : S.Source), transfer d (S.h i x) =
        value d s i * transfer d (S.constants x)) ∧
      ∀ x : S.Source, transfer d (S.total x) =
        (∑ i, value d s i) * transfer d (S.constants x)

end Langlands.Stabilization.Local.FiniteEpsilon
