# Regular parameters and the rank-one factors

This module prepares the rank-one case of Kazhdan–Patterson, *Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), Theorem I.2.6 (printed pp. 67–68, PDF
pp. 34–35). The relation to prove there is \(I'_sI'_s=1\) for a simple
reflection \(s\). The module provides two kinds of input:

- for generic unramified parameters, the composite of the two canonical
  scalar maps of lifts of \(s\) is a constant;
- a relation that holds on a nonempty open set of parameters holds
  everywhere;

together with the values of the normalizing factors of a simple reflection.

## Regular twists

`exists_isOpen_dense_isKPRegular`: let \(X\) be an inducing datum. The set
of parameters \(z\in(\mathbb C^\times)^{s+1}\) is considered for which the
central character of the unramified twist \(X_z\) is regular (`IsKPRegular`:
no nontrivial permutation fixes it). It contains an open dense set.

The proof works with one test per pair \((w,i)\) such that \(w^{-1}\) moves
\(i\). If \(w\) fixes the central character of \(X_z\), the root power
character of \((i,w^{-1}i)\) agrees with its \(w\)-transport. Evaluate both
at the uniformizer. The difference of the two values is a nonzero Laurent
polynomial in \(z\), since it is a difference of two distinct root
monomials \(z_i^n/z_j^n\) with a nonzero coefficient
(`exists_root_monomial_sub_ne_zero`). The nonvanishing set of a nonzero
Laurent polynomial is open and dense. A finite intersection of open dense
sets is open and dense.

`KPPrincipalSeriesIntertwiner.exists_eq_smul_id`: at a datum with regular
central character, every endomorphism of the genuine principal series is a
scalar multiple of the identity. This is the endomorphism case of
Proposition I.2.2, `kpPrincipalSeriesHom` (module
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof`), which
bounds the dimension by one. The identity is nonzero because some
function has a nonzero scalar value (`exists_scalarValue_ne_zero`).

## The composite at a regular parameter

`kpCanonicalScalarFamily_comp_eq_smul`: suppose \(w_1w_2=1\) and \(X_z\)
has regular central character. Then for lifts \(g_1,g_2\) the composite of
the canonical scalar maps of \(g_2\) at \(z\) and of \(g_1\) at
\(z\circ w_2^{-1}\) is multiplication by one constant \(a\) on the scalar
functions of \(X_z\). The composite family is an endomorphism of the
principal series of \(X_z\), because the Weyl pullback along \(g_1g_2\)
is \(X_z\) itself (`KPPrincipalSeriesCharacter.weylTwist_eq_self_of_perm_eq_one`).
`kpCanonicalScalarFamily_comp_eq_scalarValue` identifies the composite of
the canonical maps with the map of the composite family.

`KPCanonicalCocycleAt.of_eqOn_open`: the cleared cocycle relation
`KPCanonicalCocycleAt` (module
`Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction`) follows from
its validity for all parameters in a nonempty open set. Evaluate on the
unramified section of a fixed function and at a fixed point. Then both
sides are finite Laurent functions of \(z\):

- the normalizing denominators are Laurent polynomials;
- the families are Laurent (`IsKPRegularizedIntegralFamily`);
- so is their composite
  (`isKPLaurentIntertwinerFamily_kpUnramifiedIntertwinerFamilyComp`).

Finite Laurent functions that agree on a nonempty open set agree
everywhere (`IsFiniteLaurentFunction.eq_of_eqOn_open`).

## The factors of a simple reflection

Let \(k,k'\) be adjacent, \(k+1=k'\).

- `permutationInversions_simpleReflection_eq_singleton`: the adjacent
  transposition inverts only the root \((k,k')\).
- `kpIntertwiningNormalizingDenominator_simpleReflection`: the normalizing
  denominator is the single reciprocal Euler factor
  \(L(|\cdot|\chi_{kk'})^{-1}\) (`kpInverseTateFactor` of
  `kpAbsoluteValueCharacter F * χ k k'`).
- `kpIntertwiningNormalizationScale_simpleReflection`: the normalization
  scale is the conductor scale `kpIntertwiningConductorScale` of the root
  power character of \((k,k')\).
- `kpUnramifiedRootCharacters_weylTwist_simpleReflection`: for a lift of
  the reflection, the twisted root character of the Weyl pullback at the
  transported parameters is the inverse of that of the datum.
- `kpIntertwiningConductorScale_inv` and
  `kpIntertwiningNormalizationScale_weylTwist_simpleReflection`: a
  character and its inverse are trivial on the same principal-unit levels.
  So the pullback has the same normalization scale for the reflection.

The singleton inversion formula uses `GeneralLinear.permutationInversions_adjacentSwap`.
