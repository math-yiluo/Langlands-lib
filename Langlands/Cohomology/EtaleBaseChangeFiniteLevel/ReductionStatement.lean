import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsStatement
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.InjectiveAcyclicStatement

/-!
# Reduction of finite-level descent of cohomology classes to degree zero and acyclicity

The statement of this module says that
`BaseChangeCohomologyFiniteLevelStatement` (every étale cohomology class of
`X_L` with coefficients `π^* A` comes from some `X_E`, `E` finite over `K`)
follows from two inputs in the same setting:

* `BaseChangeSectionsFiniteLevelStatement`: global sections of `π^* B` killed
  by `π^* φ` come from global sections at some finite level killed by
  `u_E^* φ`;
* `BaseChangeInjectiveAcyclicStatement`: `π^* I` is acyclic on `X_L` for every
  injective sheaf `I` on `X`.

The argument: for an injective resolution `I` of `A`, the complex `π^* I`
is a resolution of `π^* A` by acyclic sheaves, so a class of
`H^d(X_L, π^* A)` is represented by a cocycle of global sections of `π^* I`;
the cocycle descends to a cocycle of `u_E^* I`, an injective resolution of
`u_E^* A`, and its class is the required class at level `E`.
-/

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections

universe u wL wR

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]

/-- **Reduction to degree zero and acyclicity.** In the setting of
`BaseChangeCohomologyFiniteLevelStatement`, finite-level descent of global
sections killed by a sheaf map and acyclicity of `π^* I` for injective `I`
imply that every class of `H^d(X_L, π^* A)` comes from some `X_E` with `E`
finite over `K`. -/
def BaseChangeCohomologyFiniteLevelReductionStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] : Prop :=
  BaseChangeSectionsFiniteLevelStatement (L := L) f R →
    BaseChangeInjectiveAcyclicStatement (L := L) f R →
      BaseChangeCohomologyFiniteLevelStatement (L := L) f R

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
