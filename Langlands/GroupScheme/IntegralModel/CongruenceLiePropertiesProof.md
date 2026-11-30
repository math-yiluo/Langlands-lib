# The congruence–Lie properties

The theorem
`Langlands.GroupScheme.IntegralModel.congruenceLieProperties.{u}` proves
exactly
`Langlands.GroupScheme.IntegralModel.CongruenceLiePropertiesStatement.{u}`,
the conjunction of the five statements of the module
`Langlands.GroupScheme.IntegralModel.CongruenceLieStatements`:

1. `CongruenceLieInjectivityStatement`: the kernel of the congruence–Lie
   homomorphism `congruenceLieHom` from the level-`n` congruence subgroup to
   `(𝔪ⁿ L)/(𝔪ᵐ L)`, for positive levels `n ≤ m ≤ 2n`, is the level-`m`
   subgroup, and the induced map on `G_n/G_m` is injective;
2. `CongruenceLieSurjectivityStatement`: over a Henselian base this
   homomorphism is surjective and the induced map on `G_n/G_m` is bijective;
3. `CongruenceLieFunctorialityStatement`: it commutes with homomorphisms of
   smooth integral models;
4. `CongruenceLieAdjointEquivarianceStatement`: it intertwines conjugation by
   an integral point with the adjoint action on the Lie lattice;
5. `CongruenceModelLieLatticeStatement`: over a discrete valuation ring, the
   Lie lattice of the level-`n` congruence model of an affine integral model
   is `𝔪ⁿ` times its Lie lattice.

Items 1–4 are Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*,
Proposition A.5.19(3) and Remark A.5.20, pp. 642–643, and item 5 is their
Lemma A.5.13(4) with Remark A.5.14, pp. 636–637
(`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The statement module describes the five statements and their hypotheses in
full.

## Implemented proof

The proof is the anonymous constructor applied to the five theorems that
prove the conjuncts, each imported from its own module in
`Langlands.GroupScheme.IntegralModel`:

- `congruenceLieInjectivity` (module `CongruenceLieInjectivityProof`) proves
  `CongruenceLieInjectivityStatement`;
- `congruenceLieSurjectivity` (module `CongruenceLieSurjectivityProof`) proves
  `CongruenceLieSurjectivityStatement`;
- `congruenceLieFunctoriality` (module `CongruenceLieFunctorialityProof`)
  proves `CongruenceLieFunctorialityStatement`;
- `congruenceLieAdjointEquivariance` (module
  `CongruenceLieAdjointEquivarianceProof`) proves
  `CongruenceLieAdjointEquivarianceStatement`;
- `congruenceModelLieLattice` (module `CongruenceModelLieLatticeProof`) proves
  `CongruenceModelLieLatticeStatement`.

All five are stated at the same universe `u` as the conjunction.
