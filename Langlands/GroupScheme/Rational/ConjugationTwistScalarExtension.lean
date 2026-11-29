import Langlands.GroupScheme.Rational.QuasiSplitInnerFormBaseChange
import Langlands.GroupScheme.GaloisCocycleScalarExtension

/-! # Twists by conjugation after a change of base field

A family of local isomorphisms whose discrepancy is a cocycle acting by conjugation is
transported along a change of base. For a finite Galois cover of fields and an extension of
the base field, the transported family lives on a compatible field cover of the new base and
its discrepancy is the scalar extension of the cocycle, again acting by conjugation.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace AutomorphicAction

variable {S S' : Scheme.{u}} {A G : GroupScheme S}

/-- The base change of the conjugation action along a homomorphism acts on points as
conjugation along the base-changed homomorphism. -/
theorem conjugation_baseChange_act (i : A ⟶ G) (b : S' ⟶ S) {T : Over S'}
    (h : T ⟶ ((GroupScheme.baseChange b).obj A).X)
    (v : T ⟶ ((GroupScheme.baseChange b).obj G).X) :
    ((conjugation i).baseChange b).act h v =
      (conjugation ((GroupScheme.baseChange b).map i)).act h v := by
  apply (baseChangePointsEquiv b G T).injective
  rw [baseChangePointsEquiv_act, conjugation_act, conjugation_act, map_mul, map_mul, map_inv,
    baseChangePointsEquiv_comp]

end AutomorphicAction

namespace LocalGroupIso

variable {S S' : Scheme.{u}} {G H : GroupScheme S} {U : Over S}

/-- If the discrepancy of a family of local isomorphisms is a cocycle of the group acting on
itself by conjugation, the same holds for the base-changed family and cocycle. -/
theorem HasDiscrepancy.baseChange_conjugation {e : LocalGroupIso G H U} {ξ : Cocycle G U}
    (h : e.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ) (b : S' ⟶ S) (V : Over S')
    (r : (Over.map b).obj V ⟶ U) :
    ((e.refine r).baseChangeFamily b).HasDiscrepancy
      (AutomorphicAction.conjugation (𝟙 ((GroupScheme.baseChange b).obj G)))
      (ξ.baseChange b V r) := by
  intro Z x y g
  have hact := AutomorphicAction.conjugation_baseChange_act (𝟙 G) b
    ((ξ.baseChange b V r).toFun x y) g
  rw [CategoryTheory.Functor.map_id] at hact
  rw [← hact]
  exact h.baseChange b V r x y g

end LocalGroupIso

namespace GaloisCocycle

variable {F K L M : Type u} [Field F] [Field K] [Field L] [Field M]
  [Algebra F K] [Algebra F L] [Algebra F M] [Algebra K M] [Algebra L M]
  [IsScalarTower F K M] [IsScalarTower F L M]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The family of local isomorphisms on the field cover `Spec M → Spec K` obtained from a
family on `Spec L → Spec F` by base change to `K` and restriction to the compatible cover. -/
def scalarExtensionFamily (φ : LocalGroupIso G H (cover F L)) :
    LocalGroupIso ((GroupScheme.baseChange (Spec.algebraMap F K)).obj G)
      ((GroupScheme.baseChange (Spec.algebraMap F K)).obj H) (cover K M) :=
  ((φ.refine ((Over.mapPullbackAdj (Spec.algebraMap F K)).counit.app (cover F L))).baseChangeFamily
    (Spec.algebraMap F K)).refine pullbackCoverPoint

/-- If `H` is the twist of `G` by the cocycle `ξ` acting by conjugation, then the base change
of `H` is the twist of the base change of `G` by the scalar extension of `ξ`. -/
theorem scalarExtensionFamily_hasDiscrepancy {ξ : Cocycle G (cover F L)}
    {φ : LocalGroupIso G H (cover F L)}
    (hφ : φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ) :
    (scalarExtensionFamily (K := K) (M := M) φ).HasDiscrepancy
      (AutomorphicAction.conjugation (𝟙 ((GroupScheme.baseChange (Spec.algebraMap F K)).obj G)))
      (scalarExtension (K := K) (M := M) ξ) :=
  LocalGroupIso.HasDiscrepancy.refine
    (hφ.baseChange_conjugation (Spec.algebraMap F K) _ _) pullbackCoverPoint

end GaloisCocycle

/-- Let `L` be a field over `F`, `K` an extension of `F` and `M` a field over `K` and `L`
compatibly with `F`. If a family `φ` of local isomorphisms from `G` to `H` on the cover
`Spec L → Spec F` has discrepancy a cocycle `ξ` of `G` acting by conjugation, then the family
`GaloisCocycle.scalarExtensionFamily φ` from the base change of `G` to the base change of `H`
on the cover `Spec M → Spec K` has discrepancy `GaloisCocycle.scalarExtension ξ`, again acting
by conjugation. -/
def ConjugationTwistScalarExtensionStatement : Prop :=
  ∀ (F K L M : Type u) [Field F] [Field K] [Field L] [Field M]
    [Algebra F K] [Algebra F L] [Algebra F M] [Algebra K M] [Algebra L M]
    [IsScalarTower F K M] [IsScalarTower F L M]
    (G H : GroupScheme (Spec (CommRingCat.of F))) (ξ : Cocycle G (GaloisCocycle.cover F L))
    (φ : LocalGroupIso G H (GaloisCocycle.cover F L)),
    φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
    (GaloisCocycle.scalarExtensionFamily (K := K) (M := M) φ).HasDiscrepancy
      (AutomorphicAction.conjugation (𝟙 ((GroupScheme.baseChange (Spec.algebraMap F K)).obj G)))
      (GaloisCocycle.scalarExtension (K := K) (M := M) ξ)

theorem conjugationTwistScalarExtension : ConjugationTwistScalarExtensionStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hφ =>
    GaloisCocycle.scalarExtensionFamily_hasDiscrepancy hφ

end Langlands.GroupScheme
