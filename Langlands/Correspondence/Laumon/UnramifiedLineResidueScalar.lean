import Langlands.Correspondence.Laumon.UnramifiedLineResidueScalarProof
import Langlands.Tactic.ExactModProofsLenient

/-!
# The residue automorphism acts on the trivialized unramified line by the character

This file proves `UnramifiedLineResidueScalarStatement` (module
`Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`): for a finite field `k`,
an unramified `ℓ`-adic character `χ` of `Gal(K^sep/K)`, `K = k((t))`, and `σ' ∈ Gal(K^sep/K)`,
the endomorphism `pullbackTransportScalar` of the unit on the strict residue field `k̄`, built
from the residue automorphism of `σ = completionRestriction k σ'` and any trivialization `T` of
the pullback of the unramified line, multiplies the degree-zero cohomology of the stalk complex
by `χ(σ')`. Laumon (1987), (2.1.2.1) and (2.5.2); Henniart (1988), §4.3.

The proof applies `homologyFunctor_zero_map_pointComplexMap_pullbackTransportScalar` (module
`Langlands.Correspondence.Laumon.UnramifiedLineResidueScalarProof`) with the residue section lemma
`upperStarSectionMap_strictResidueGalois` and `scalarEndRingHom_asHom_eq_regularEndRingHom`. The
statement's body abstracts its proof subterms into auxiliary constants, while the lemma carries
them inline; the two propositions agree except at proofs, and `exact_mod_proofs_lenient`
(module `Langlands.Tactic.ExactModProofsLenient`) closes the goal without unfolding.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The residue automorphism acts on the trivialized unramified line by `χ(σ')`.** Laumon (1987),
(2.1.2.1) and (2.5.2). -/
theorem unramifiedLineResidueScalar : UnramifiedLineResidueScalarStatement.{u} := by
  unfold UnramifiedLineResidueScalarStatement
  intro k _ _ ℓ _ χ σ' T
  have hR := scalarEndRingHom_asHom_eq_regularEndRingHom ℓ (Spec (.of (strictResidueRing k)))
    (χ.1 σ')
  exact_mod_proofs_lenient (homologyFunctor_zero_map_pointComplexMap_pullbackTransportScalar
    (Profinite.padicAlgClRingObj ℓ) (Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ'))
    (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ'))
    ((adicSheafEquivCondensedMod ℓ (Spec (.of k))).functor.obj (unramifiedLine k ℓ χ).obj) T rfl _
    (fun w _ => upperStarSectionMap_strictResidueGalois k ℓ χ σ' w) hR)

end Langlands.Henniart.Laumon
