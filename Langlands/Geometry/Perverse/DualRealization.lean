import Langlands.Geometry.Perverse.DualImage
import Langlands.Geometry.Perverse.DescentTensor

/-! # Comparing arithmetic and Weil Verdier duals -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

set_option maxHeartbeats 1200000 in
theorem dualRealization {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (K : Db ℓ X.left) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let R := weilRealization k ℓ X
    Nonempty (R.obj (verdierDual ℓ (X := X) K) ≅ weilDual (R.obj K)) :=
  dualRealizationOfImage (X := X) K ⟨realizationTensorRight (X := X) K⟩ (dualImage X K)

end Langlands.Geometry.Perverse.WeightAmplification
