import Langlands.Geometry.Perverse.MixedGeneration
import Langlands.Geometry.Perverse.MixedFiniteComplement

/-! # Local mixedness and generic duality -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Mixedness of the restriction to some open neighbourhood of a point. -/
def WeilMixedNear {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (ι : PadicAlgCl ℓ →+* ℂ)
    (x : X) : ObjectProperty (WeilComplex k ℓ X) :=
  fun K ↦ ∃ U : X.Opens, x ∈ U ∧ WeilMixed ι ((WeilComplex.upperStar U.ι).obj K)

/-- Zariski locality for mixed complexes and mixedness of the dual near
the generic point of an integral scheme. -/
def MixedLocalityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))],
    (∀ x : X, (WeilMixedNear (k := k) ι x).IsTriangulated ∧
      (WeilMixedNear (k := k) ι x).IsClosedUnderIsomorphisms) ∧
    (∀ K : WeilComplex k ℓ X, WeilMixed ι K ↔ ∀ x : X, WeilMixedNear ι x K) ∧
    ∀ [AlgebraicGeometry.IsIntegral X] (K : WeilComplex k ℓ X),
      WeilMixed ι K → WeilMixedNear ι (genericPoint X) (weilDual K)

end Langlands.Geometry.Perverse
