# From ordered and principal transfer to the mixed comparison inputs

`MixedAllSource.allSource` proves `MixedAllSource.AllSourceStatement`. It
constructs a witness of `MixedAllBranch.Inputs E U.J T.move`. Thus the
expansion `E`, the duality of the given Aubert family `U` and the component
map from `P.y` to `P.x` are fixed throughout the proof.

In AGIKMS, Lemma 7.6.2, the smaller parameter permits the use of the two
endoscopic character relations. At the marked component one occurrence of
the GL block forms the negative factor. The proof of Lemma 4.4.4 explains
why the comparison needs both ordered factors at each component.
The construction here is conditional on the common comparison and hatted
family statements, the alignment, model and geometric hypotheses, the
assignment and star identities, and `MixedAllSource.Data`. It supplies
the local inputs for this comparison and leaves the evaluation of the
packet coefficient separate.

## Two distinguished components

Apply `MixedAllCommon.AllCommonStatement` with its lemmas, the alignment,
the models and the ordered cuts. This gives `MixedAllFactors.Conditions`
for `U.J` and `T.move`. Set `s₁ = T.move.symm (P.p.component P.p.flipAll)`.
In case (c), `MixedAmbientFamily.exists_hatted` uses the common parity,
Weil models, constituent at the head of the chain and conjugacy of the
mixed block to choose a single hatted family `Y`. Apply `Data.rows` to
this family. At zero the positive list is `Y.X`. At `s₁` it omits the last
occurrence, the distinguished GL block. Both lists retain the mixed block.

For each of these positive pairs, `Aligned.principal` gives ECR1 at both
keys. The source part of `Data.matching` supplies a twisted test for each
connected test (`ToGL`). The target part goes in the opposite direction
(`FromGL`) and yields a nonzero connected value as follows.

* `nonvanishing` chooses a row pair from `PositiveRows`. The target group
  isomorphism conjugates the pinned involution `glTwist` to the twist in
  the packet table. The latter is therefore continuous and involutive.
* In `extended_test`, `BaseChange.exists_compact_openSubgroup_symm_mem`
  with exponent two gives a compact open subgroup stable under the inverse
  twist inside each open subgroup. Apply
  `BaseChange.exists_twistedDistribution_test_values` to the singleton
  family of the prescribed irreducible admissible GL representation.
  Its extension is an injective intertwiner, so we can prescribe twisted
  character value one on a test $f$.
* Choose a matching connected test $t$ by `FromGL`. Target ECR1 identifies
  the connected packet value at $t$ with the twisted value at $f$, hence
  with one. This proves `MixedFactorSign.Nonvanishing` in both cases.

At zero, [`Transfers.negative_degree_zero`](../Classification/PrincipalPoint.md)
computes the degree of the negative source key by writing the twisted
factor as the twist of the empty multiset. Alignment
gives equality of group indices and `Data.zero` gives identity duality
with sign one. At `s₁` the target negative multiset is the singleton
`{c.pres.gl c.T.j}` by the range facts. `Aligned.singleton` uses its
co-temperedness and the assigned Aubert family with its star identity.
The infinitesimal data are `U.R`, with the class equivalence and block
identity from `Data`. Splitting on the optional quadratic lift gives the
ordinary and conjugate duality cases of `classes_dual`.

## All other components

The helper `input` constructs `MixedAllFactors.Input`. At source degree
zero it takes scalar one and uses the group equality and `Data.zero`.
At nonzero degree the signed principal comparison supplies source matching,
a scalar whose square is one, a change of key and the principal Aubert
identity. Adjoin ECR1 at both keys from the aligned range. This gives the
positive input using `Data.pos`.

On the negative side first test whether the target factor is co-tempered.
If so, `negative` selects its row from `U` using the target degree bound.
Alignment identifies the source key with the original key of that row's
swap. The swap's group equality and the source side identification then
transport `Conditions.negSquare` to the target group. Together with
surjectivity, the presentation, assignment and star identity, these give
`Negative.ofFamily`. Its factor scalar witnesses `NegativeInput`.
Otherwise apply `input` on the negative keys, invoking `Data.neg` only at
nonzero source degree. Neither ambient key needs to be co-tempered.

The reference is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 4.4.4 (pp. 89–91) and §7.6, Lemma 7.6.2
(pp. 135–136), `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
