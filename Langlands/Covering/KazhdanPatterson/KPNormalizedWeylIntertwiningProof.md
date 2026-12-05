# Kazhdan–Patterson, Theorem I.2.6: proof

The statement `KPNormalizedWeylIntertwiningStatement` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement`)
is the Weyl composition law \(I'_{w_1w_2}=I'_{w_1}I'_{w_2}\) for the
normalized intertwiners of the Kazhdan–Patterson cover of
\(\mathrm{GL}_{s+1}(F)\). It is formulated with all normalizing denominators
cleared. Source: D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), Theorem I.2.6, printed pp. 67–71 (PDF
pp. 34–38).

The theorem `kpNormalizedWeylIntertwining` proves the statement. It applies
`kpNormalizedWeylIntertwining_of_rationality` to `kpIntertwiningRationality`
(module `Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof`).

`kpNormalizedWeylIntertwining_of_rationality` derives the statement from
`KPIntertwiningRationalityStatement`: the Laurent continuation of the
pole-cleared standard intertwiners (Proposition I.2.3(b) and the
continuation on printed p. 66). It uses no other hypothesis. The generality
of the statement is kept:

- every \(n\) with \(n\ne0\) in \(F\), including \(|n|<1\);
- the Hilbert symbol or its inverse;
- every splitting, coefficient character, inducing datum, pair of
  permutations and lifts, uniformizing element and Haar measure.

The proof has two parts.

1. The reduction to simple reflections,
   `kpNormalizedWeylIntertwiningAtCover_of_rankOne` (module
   `Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction`).
2. The rank-one case, `kpCanonicalCocycleAt_simpleSwap` (module
   `Langlands.Covering.KazhdanPatterson.KPRankOneCocycle`). The adjacent
   pair \(k,k+1\) is written as `i.castSucc`, `i.succ` for \(i<s\).

The rank-one case needs two properties of the pairing \(H\):

- `hilbertNormResiduePairing_skew`: the Hilbert symbol and its inverse are
  skew. This follows from `KTheory.hilbertNormResidue_mul_swap`.
- `hilbertNormResiduePairing_radical`: their radical in the first variable
  is \(F^{\times n}\). If \((a,b)=1\) for all \(b\), the class of \(a\) is
  trivial by the nondegeneracy of the induced pairing on
  \(F^\times/F^{\times n}\) (`KTheory.hilbertNormResidue_localLaws`).
  Conversely, the symbol takes values in the \(n\)-th roots of unity, so
  it is trivial on \(n\)-th powers.
