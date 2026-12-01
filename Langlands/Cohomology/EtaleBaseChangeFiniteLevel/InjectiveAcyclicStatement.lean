import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement

/-!
# Injective sheaves become acyclic on a separable algebraic base change

In the setting of `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`
(a separable algebraic extension `L / K`, a quasi-compact quasi-separated
`f : X ⟶ Spec K` and the projection `π : X_L ⟶ X`), the statement of this
module says: for every injective sheaf `I` of `R`-modules on the small étale
site of `X`, the inverse image `π^* I` has no étale cohomology on `X_L` in
positive degrees.

By SGA 4, Exposé VII, Corollaire 5.8, `H^q(X_L, π^* I)` is the filtered
colimit of the groups `H^q(X_E, u_E^* I)` over the intermediate fields `E`
finite over `K`; each `u_E : X_E ⟶ X` is étale, so `u_E^* I` is injective and
these groups vanish for `q > 0`.
-/

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]

/-- **Injective sheaves become acyclic on `X_L`.**
For a separable algebraic extension `L / K`, a quasi-compact
quasi-separated `f : X ⟶ Spec K` and an injective sheaf `I` of `R`-modules on
the small étale site of `X`, the cohomology `H^{q+1}(X_L, π^* I)` vanishes for
every `q : ℕ`. -/
def BaseChangeInjectiveAcyclicStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f] : Prop :=
  ∀ (I : ModuleSheaf X R), Injective I → ∀ q : ℕ,
    IsZero ((cohomology (geometricScheme (L := L) f) R (q + 1)).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj I))

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
