# Proof of the inducing and the ambient comparison with a common Aubert duality

Module `Langlands.Endoscopy.CoTempered.MixedComparisonPairProof`.

It proves `MixedComparisonPairStatement` (module `MixedComparisonPair`) as
`mixedComparisonPair`, the pair of `mixedInducingComparison` and
`mixedAmbientComparison`. The source is AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3), §7.6 case (c), where Lemma 4.4.4 is applied to the inducing and to the
ambient pair of parameters.

## The inducing comparison

`mixedInducingComparison` applies the premise `MixedComparisonAssemblyStatement` with the
duality `irrEquiv J onto hg.symm` and the positive dualities `irrEquiv J onto (hp s).symm`;
their `HEq` with `J.dual` is `irrEquiv_heq`. The positive twisted families are
`(Kc s).twisted`. The hypothesis of the assembly on the change of positive key follows
from `KeyChange.key` and the premise `TransportMatchingStatement`. The connected test
`(D.choice y s).pos.atKey rfl (cast _ t)` is `HEq` to `(D.choice x (move s)).pos.atKey rfl t`
by `atKey_heq` at both keys and `cast_heq`. The assembly returns positive factors `pos`,
a twist comparison on the even orthogonal kind, and the commutation clause with the negative
factors `(N s).factor`. `MixedComparison.comparison` assembles these with `move`, its
determinant compatibility and `J.sign ^ 2 = 1`. Its fields `move`, `sign` and `neg` are the
prescribed ones by definition, and its duality is `HEq` to `J.dual` by `irrEquiv_heq`.

## The ambient comparison

`mixedAmbientComparison` applies the premise `MixedBranchFactorsStatement` (with the
premise `MixedComparisonAssemblyStatement`) to the same choices: `irr := irrEquiv Jd onto
hG.symm`, the positive dualities `irrEquiv Jd onto (hp s).symm`, the twisted families
`(Kc s).twisted`, and the change of positive key from `KeyChange.key`. It obtains `T` with
`T.move = move`, `T.dual = irr`, the negative factors and `MixedBranch.Factors E T`. It
rewrites `T.dual` by `irr` and concludes with `irrEquiv_heq`.
