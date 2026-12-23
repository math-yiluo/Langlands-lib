import Langlands.GroupScheme.Torus.LatticeGalois
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Realization of a Galois lattice with a map to the cocharacters of a torus -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A finite free integral Galois module with open kernel and an equivariant map
to the cocharacters of `T` can be realized by a torus `S` and a morphism `S ⟶ T`.
The comparison uses the given separable closure `K` of `F`. -/
def TorusGaloisCocharacterRealizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Representation ℤ (K ≃ₐ[F] K) M),
    IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (y : M →+ cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
    (∀ σ m, y (ρ σ m) = cocharacterLattice.galoisRepresentation F K T σ (y m)) →
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (f : S ⟶ T)
      (e : M ≃+ cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)),
      IsTorus S.toGrp ∧
      (∀ σ m, e (ρ σ m) = cocharacterLattice.galoisRepresentation F K S σ (e m)) ∧
      ∀ m, e m ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = y m

end Langlands.GroupScheme
