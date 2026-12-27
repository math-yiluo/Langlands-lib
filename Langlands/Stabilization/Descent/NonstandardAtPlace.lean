import Langlands.Stabilization.Descent.NonstandardLocalization
import Langlands.Stabilization.Descent.NonstandardPlaces
import Langlands.Stabilization.Descent.NonstandardOrbital
import Langlands.Endoscopy.Nonstandard.UnitTransfer

/-! # Nonstandard scales at the completions of a number field -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Global.CompletionPadic Endoscopy.Weighted Endoscopy.Nonstandard Local

variable {F : Type} [Field F] [NumberField F] {v : Place F}
  {A B : Pinned F} {P Q : LocalPin v}

/-- The two tori use the same embedding of geometric fields. -/
structure Specialization (T : Triple A B) (U : Triple P Q) where
  embedding : AlgebraicClosure F →ₐ[F] AlgebraicClosure (Geometric.AtPlace F v)
  first : TorusExtension A P
  second : TorusExtension B Q
  compatible :
    letI : Algebra (AlgebraicClosure F) (AlgebraicClosure (Geometric.AtPlace F v)) :=
      embedding.toRingHom.toAlgebra
    letI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure (Geometric.AtPlace F v)) :=
      IsScalarTower.of_algebraMap_eq' embedding.comp_algebraMap.symm
    first.Coroots ∧ second.Coroots ∧ Localizes T U first second

/-- The unit hypothesis of VI.5.6 applies to all localized signed-root
scales outside the prescribed set. -/
def NonstandardAtPlaceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (v : FinitePlace F) (b : ℚ), IsScaleUnit v b ↔ RatPrimeUnit (residuePrime v) b) ∧
    ∀ (A B : Pinned F) (T : Triple A B) (v : Place F)
      (P Q : LocalPin v) (U : Triple P Q) (s : Specialization T U),
      (∀ i, s.first.index (T.τ i) = U.τ (s.second.index i) ∧ T.b i = U.b (s.second.index i)) ∧
      ∀ (V : Finset (Place F)), GoodPlaces T V → v ∉ V →
        ∀ w : FinitePlace F, v = Sum.inr w →
          (∀ i, 0 < U.b i ∧ RatPrimeUnit (residuePrime w) (U.b i)) ∧
          U.j.LatticeCompatible (residuePrime w)

end Langlands.Stabilization.Descent.Nonstandard
