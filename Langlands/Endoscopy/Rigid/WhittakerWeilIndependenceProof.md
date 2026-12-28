# Independence of (5.10) on strongly regular matching pairs

The argument uses T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
Proposition 5.6 (printed pp. 601–602), and §5.4, formula (5.10) (printed p. 608).

`rigidWhittakerWeilIndependence` proves `RigidWhittakerWeilIndependenceStatement` of
`Langlands.Endoscopy.Rigid.WeilSpecializationStatement`. For any rigid inner twist and a
pair `(γ, δ')` satisfying `IsStrongRigidMatch` after the inverse twist, any two values
of (5.10) at that pair agree.

## Hypotheses

Work over a nonarchimedean local field of characteristic zero with the prescribed local
invariant, canonical extension, surjective level projections and torus family of Theorem 4.8.
The refined datum `D` has a pinned realization with refinement `ṡ`. The Weil transfer data
use that realization, with the root Artin family on each maximal torus of `G`. Assume
`Weil.QuasiSplitChoiceExistsStatement`. The factor `Δ` satisfies `IsWhittakerNormalizedPrime`
for the inverse datum `D'` and a nonzero scalar `ε`.

## The argument

The factor (5.10) for `ṡ` is (5.1) for `ṡ⁻¹`, because `⟨c, ṡ_S⟩ = ⟨c, ṡ_S⁻¹⟩⁻¹` and the transported refinement of
`ṡ⁻¹` is `ṡ_S⁻¹` (`isRigidFactorValue'_iff_inv` of
`Langlands.Endoscopy.Rigid.WhittakerFactorInverse`).

The lemma `rigidWhittakerWeilIndependence_of` implements the reduction in three steps.

1. The prime normalization includes `IsInverseDatum D D'`. Applying
   `IsPinnedRigidDatum.of_inverseDatum` gives the pinned realization of `D'` with
   refinement `ṡ⁻¹`. The endoscopic subgroups agree and the image of `ṡ⁻¹` is
   `D'.s = D.s⁻¹`, so the lattice map and central identification stay unchanged.
2. Apply `RigidWhittakerWeilTrivialStatement` with the prescribed choices premise and
   the given Weil data. Every value of (5.10) for `ṡ` and the trivial rigid inner twist
   at `(γ, δ₀)` is `Δ(γ, δ₀)`. By `isRigidStableFactor_inv_iff` this is precisely
   `IsRigidStableFactor` for `ṡ⁻¹`.
3. The private lemma `isLocalInvariant_of_eq_invariant` uses function extensionality
   to rewrite `inv` to `Local.invariant F K` and applies `IsLocalInvariant.nonarchimedean`.
   The strong match uses the same pinnings, lattice map and inverse twist in both data.
   Convert each of the two values separately by `isRigidFactorValue'_iff_inv` and apply
   `RigidFactorIntrinsicIndependenceStatement` to `D'` and `ṡ⁻¹` with this match, the
   local invariant and the stable factor from step 2. No comparison between the two
   sets of auxiliary choices is needed in the reduction.

The final theorem applies this lemma with `rigidFactorIntrinsicIndependence` from
`Langlands.Endoscopy.Rigid.IntrinsicIndependenceProof` and `rigidWhittakerWeilTrivial`
from `Langlands.Endoscopy.Rigid.WhittakerWeilTrivialProof`. The prescribed choice
existence statement remains a hypothesis as in the stated independence result.
