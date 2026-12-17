# Frobenius and scalar multiplication on affine commutative groups

`Langlands.GroupScheme.affineFrobeniusPeriod` proves
[`AffineFrobeniusPeriodStatement`](AffineFrobeniusPeriod.md). Write
\(q=\#k\) for the order of the finite base field. The key distinction is
between raising each matrix entry to a power, which describes Frobenius,
and taking a power by matrix multiplication, which describes a multiple
of a group homomorphism.

## Frobenius as a group endomorphism

For every \(m\ge 0\), `Scheme.Hom.absoluteFrobenius` gives the
\(q^m\)-power Frobenius over \(k\). It acts as the identity on
\(\operatorname{Spec}k\). Naturality with respect to both projections
of a product identifies Frobenius on the product with the product of
the two Frobenius maps. Applying naturality to the unit and multiplication
of a commutative group scheme \(G\) now gives a group endomorphism
\(F_{G,m}\), defined as `Langlands.CommGroupScheme.cardinalFrobenius`.

`cardinalFrobenius_spec` identifies its underlying scheme map.
Since equality of these maps implies equality of group homomorphisms,
`eq_cardinalFrobenius` gives uniqueness and `cardinalFrobenius_naturality`
lifts naturality to group schemes. These assertions hold for arbitrary
commutative group schemes over \(k\).

## A single pair of exponents

Now suppose \(G\) is affine and locally of finite type over \(k\).
`affineLinearEmbeddingStatement` gives a closed immersion
\(\rho:G\hookrightarrow \mathrm{GL}_N\). Consider the functions
\[
  P_i:M_N(k)\longrightarrow M_N(k),\qquad P_i(C)=C^{q^i}
  \quad (i\ge 0).
\]
The set of functions on this finite set is finite. Thus `matrix_period`
finds \(i<j\) with \(P_i=P_j\). Set \(e=i\) and \(m=j-i>0\). Then
\[
  C^{q^e}=C^{q^{m+e}} \qquad \text{for every }C\in M_N(k).
\]
This includes singular matrices, which can occur as coefficients even
when the universal matrix is invertible.

## Comparing the two kinds of powers

Let \(B=k[G]\) and let \(M\in M_N(B)\) be the universal matrix of
\(\rho\). Choose a \(k\)-basis \((b_t)\) of \(B\). The supports of the
entries of \(M\) have finite union \(S\), so
\(M=\sum_{t\in S}b_t C_t\) for matrices \(C_t\) over \(k\).
The two inclusions of \(B\) in \(B\otimes_k B\) give two points of
\(G\) that commute. Their images under \(\rho\) commute as well
(`coeffMatrix_tensor_commute`). Applying the two basis coordinate
functionals to the respective tensor factors of this commutation
identity gives \(C_sC_t=C_tC_s\) (`coefficient_matrices_commute`).

For any commutative \(k\)-algebra \(A\) and \(k\)-algebra map
\(g:B\to A\), write \(M(g)\) for the entrywise evaluation. The
coefficient matrices still commute after scalar extension to \(A\).
As \(q^r\) is a power of the characteristic of \(k\),
`sum_pow_expChar_pow` applies to their scalar multiples and yields
\[
  M(g)^{q^r}=\sum_{t\in S} g(b_t)^{q^r} C_t^{q^r}.
\]
For the zero algebra or an empty matrix index set the matrix equality
is immediate by uniqueness. In all other cases the scalar embedding
of \(k\) gives the required characteristic on the matrix ring.

Put \(f(b)=g(b)^{q^m}\). Comparing the expansions for \((f,e)\)
and \((g,m+e)\) gives
\[
  M(f)^{q^e}=M(g)^{q^{m+e}}.
\]
Indeed, \(f(b_t)^{q^e}=g(b_t)^{q^{m+e}}\), and the matrix factors
agree by the common repetition over \(k\). This is `matrix_period_map`.

## From test algebras to morphisms

By full faithfulness of `algSpec`, Frobenius on \(\operatorname{Spec} A\)
comes from a \(k\)-algebra endomorphism of \(A\). `frob_on_affine` uses
`Scheme.iterateFrobenius_Spec` to identify it with \(a\mapsto a^{q^m}\).
Hence if \(g\) represents \(x\in G(A)\), naturality identifies \(f\)
above with the coordinates of \(F_{G,m}(x)\). Since \(\rho\) is a
monomorphism, the matrix identity gives
\(F_{G,m}(x)^{q^e}=x^{q^{m+e}}\) in \(G(A)\), including for nonreduced
\(A\).

Evaluation is additive in the homomorphism (`GroupScheme.evalHom`),
so `comp_nsmul` turns the two powers into evaluations of multiples.
Take \(A=B\) and \(x\) the isomorphism \(\operatorname{Spec} B\to G\)
from `Lie.coordinateIso`. Cancelling this isomorphism proves
\[
  [q^e]\circ F_{G,m}=[q^{m+e}]_G.
\]

## Relation to the quasi-lift

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.3,
pp. 123–124, uses extension groups to obtain a quasi-lift. The matrix
argument here gives an auxiliary identity for a different route. For
an affine kernel \(R\hookrightarrow P\) as in that proposition, choose
\(e,m\) for \(R\). Naturality makes \([q^e]\circ F_{P,m}-[q^{m+e}]_P\)
vanish on \(R\). Constructing a quasi-lift and proving the assertion
about Tate modules lie outside this theorem.

The source is `ngo-2010-fundamental-lemma-published`, *Publ. Math. IHÉS*
**111** (2010), [published edition](https://doi.org/10.1007/s10240-010-0026-7),
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
