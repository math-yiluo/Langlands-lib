import Langlands.AlgebraicGeometry.PointTopology.Affine
import Mathlib.RingTheory.FiniteType
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite sign covers for real affine points -/

noncomputable section

open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A finite cover of the real points by preconnected sets on which a prescribed
finite family of regular functions has constant signs. -/
def RealAffineCellsStatement (A : Type) [CommRing A] [Algebra ℝ A] [Algebra.FiniteType ℝ A]
    (F : Finset A) : Prop :=
  ∃ S : Set (Set (AlgPoint ℝ A ℝ)), S.Finite ∧ ⋃₀ S = Set.univ ∧
    ∀ Z ∈ S, IsPreconnected Z ∧
      ∀ f ∈ F, ∀ x ∈ Z, ∀ y ∈ Z, SignType.sign (x f) = SignType.sign (y f)

#check RealAffineCellsStatement

end Langlands.Stabilization.Local.WeightedReal
