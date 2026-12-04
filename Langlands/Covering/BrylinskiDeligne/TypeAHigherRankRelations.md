# Consequences of the type A Steinberg relations in rank at least two

The module `Langlands.Covering.BrylinskiDeligne.TypeAHigherRankRelations` works in
the torus-defect quotient `TorusDefectQuotient F (typeASteinbergData r)` of
`Langlands.Covering.KazhdanPatterson.TypeASteinberg`, for a field \(F\) and
\(r\ne 1\) (in the cases used, \(r\ge 2\)). There the field `rank` of the data is
`.atLeastTwo`, so the root generators satisfy root additivity (A), the
commutator relations (B) and torus multiplicativity (C). The module derives the
standard consequences of these relations needed for the higher-rank
presentation. It contains no statement of the Library's statement files; all
its results are auxiliary lemmas.

## Root generators

`x r F i j t` is the root generator `TorusDefectQuotient.rootGenerator` at the
pair \((i,j)\) when \(i\ne j\), and \(1\) when \(i=j\) (`x_self`). The value
\(1\) on the diagonal only makes statements uniform; every lemma about root
generators assumes the positions distinct where it matters. From (A):
`x_add` (\(x_{ij}(s)x_{ij}(t)=x_{ij}(s+t)\)), `x_zero`, `x_neg`, and `xHom`, the
root generator as a homomorphism from `Multiplicative F`.

From (B) (`rootGenerator_commutator`, which reads the branch `.atLeastTwo` of
`TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations`):

- `x_commutator`: \([x_{ij}(t),x_{jk}(u)]=x_{ik}(tu)\) for distinct \(i,j,k\);
- `x_commute`: \(x_{ij}(t)\) and \(x_{kl}(u)\) commute when \(j\ne k\) and
  \(l\ne i\);
- `conj_x_of_commute`, `conj_x_consec`, `conj_x_consec'`: the same facts as
  formulas for the inner automorphism `MulAut.conj`, namely
  \(x_{ij}(t)x_{jk}(u)x_{ij}(t)^{-1}=x_{ik}(tu)x_{jk}(u)\) and
  \(x_{jk}(u)x_{ij}(t)x_{jk}(u)^{-1}=x_{ik}(-tu)x_{ij}(t)\).

`exists_third` gives a third position \(k\notin\{i,j\}\) when \(r\ne 1\) and
\(i\ne j\) (so that \(r\ge 2\)).

## Weyl words and torus words

`weyl r F i j a` is \(w_{ij}(a)=x_{ij}(a)\,x_{ji}(-a^{-1})\,x_{ij}(a)\) and
`tor r F i j a` is \(h_{ij}(a)=w_{ij}(a)\,w_{ij}(-1)\) for \(a\in F^\times\).
For \(i\ne j\) they are the Library's `TorusDefectQuotient.weylWord` and
`TorusDefectQuotient.torusWord` at the pair \((i,j)\) (`weyl_eq`, `tor_eq`). By
(A), \(w_{ij}(-a)=w_{ij}(a)^{-1}\) (`weyl_neg`); by (C),
\(h_{ij}(a)h_{ij}(b)=h_{ij}(ab)\) (`tor_mul`), \(h_{ij}(1)=1\) and
\(h_{ij}(a)^{-1}=h_{ij}(a^{-1})\).

For \(k\notin\{i,j\}\), conjugation by \(w_{ij}(a)\) acts as the signed
permutation matrix of \(w_{ij}(a)\) does on the matrices \(1+tE_{kl}\):

| lemma | conjugate of | result |
| --- | --- | --- |
| `conj_weyl_left` | \(x_{ik}(u)\) | \(x_{jk}(-a^{-1}u)\) |
| `conj_weyl_right` | \(x_{jk}(u)\) | \(x_{ik}(au)\) |
| `conj_weyl_left'` | \(x_{ki}(u)\) | \(x_{kj}(-au)\) |
| `conj_weyl_right'` | \(x_{kj}(u)\) | \(x_{ki}(a^{-1}u)\) |
| `conj_weyl_disjoint` | \(x_{kl}(u)\), \(k,l\notin\{i,j\}\) | \(x_{kl}(u)\) |
| `conj_weyl_self` | \(x_{ij}(u)\) | \(x_{ji}(-a^{-1}ua^{-1})\) |
| `conj_weyl_self'` | \(x_{ji}(u)\) | \(x_{ij}(-aua)\) |

`conj_weyl_left` and `conj_weyl_right'` are computed factor by factor from the
commutator formulas; `conj_weyl_right` and `conj_weyl_left'` follow from them by
`conj_weyl_of_neg`, using \(w_{ij}(-a)=w_{ij}(a)^{-1}\). `conj_weyl_self` writes
\(x_{ij}(u)=[x_{ik}(u),x_{kj}(1)]\) with a third position \(k\) and conjugates
both entries of the commutator. Composing two Weyl conjugations gives the torus
formulas `conj_tor_left` (\(x_{ik}(u)\mapsto x_{ik}(au)\)), `conj_tor_right`
(\(x_{jk}(u)\mapsto x_{jk}(a^{-1}u)\)), `conj_tor_left'`
(\(x_{ki}(u)\mapsto x_{ki}(a^{-1}u)\)), `conj_tor_right'`
(\(x_{kj}(u)\mapsto x_{kj}(au)\)), `conj_tor_disjoint` and `conj_tor_self`
(\(x_{ij}(u)\mapsto x_{ij}(a^2u)\)).

`weyl_rankOne` is the rank-one relation (B′),
\(w_{ij}(a)\,x_{ij}(u)\,w_{ij}(-a)=x_{ji}(-a^{-2}u)\), in the exact form of the
field `rankOneRelations` of `SteinbergPresentationData`.

These are the type A cases of Steinberg, *Lectures on Chevalley Groups*,
University Lecture Series 66, AMS, 2016, Chapter 6, Lemma 37 (printed p. 44,
PDF p. 57): (a) for \(w'_\alpha(t)x'_\beta(u)w'_\alpha(-t)\), including the case
\(\beta=\alpha\), which in rank at least two Steinberg also derives from (B) by
writing \(x_\alpha\) through a commutator, and (d) for
\(h'_\alpha(t)x'_\beta(u)h'_\alpha(t)^{-1}=x'_\beta(t^{\langle\beta,\alpha\rangle}u)\).
In type A with \(\alpha=\varepsilon_i-\varepsilon_j\) the exponent
\(\langle\beta,\alpha\rangle\) is \(1\) for \(\beta=\varepsilon_i-\varepsilon_k\)
and \(\beta=\varepsilon_k-\varepsilon_j\), \(-1\) for
\(\beta=\varepsilon_j-\varepsilon_k\) and \(\beta=\varepsilon_k-\varepsilon_i\),
\(2\) for \(\beta=\alpha\) and \(0\) for disjoint pairs, as in the formulas above.
The constants \(c=\pm1\) of Lemma 37(a) are the signs in the table.

## Maps induced by injective maps of positions

For an injective map \(e\) from `Fin (n + 1)` to `Fin (N + 1)` with \(N\ne 1\),
`embed` is the homomorphism

```
TorusDefectQuotient F (typeASteinbergData n) →* TorusDefectQuotient F (typeASteinbergData N)
```

sending \(x_{ij}(t)\) to \(x_{e(i)e(j)}(t)\) (`embed_rootGenerator`, `embed_x`,
`embed_weyl`, `embed_tor`). It is `TorusDefectQuotient.evaluate`, so the
relations of the source must hold for the images
(`embed_satisfiesSteinberg`, `embed_satisfiesTorus`): (A) is `x_add`; if
\(n=1\) the source has (B′), which is `weyl_rankOne`; otherwise the source has
(B), whose three cases (consecutive pairs, reversed consecutive pairs,
non-concatenating pairs) are `x_commutator` and `x_commute` at the image
positions, injectivity of \(e\) preserving which case occurs; (C) at a pair is
(C) of the target at the image pair. The right-hand sides of (B) in the three
cases are evaluated by `commutatorProduct_consec`, `commutatorProduct_rev` and
`commutatorProduct_disjoint`, which compute the product of the list
`commutatorTerms` of `typeASteinbergData` for an arbitrary family of elements of
a group. The case \(n=1\) embeds the rank-one
quotient at two positions, and \(e=\) `Fin.castSucc` embeds the quotient of rank
\(N-1\) at the positions other than the last.
