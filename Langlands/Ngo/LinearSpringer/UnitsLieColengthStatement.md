# The Lie algebra colength of the units of the spectral order

The module `Langlands.Ngo.LinearSpringer.UnitsLieColengthStatement` uses the
namespace `Langlands.Ngo.LinearSpringer`, the spectral order of
`Langlands.Ngo.LinearSpringer.SpectralOrder` and the unit group schemes of
`Langlands.GroupScheme.FiniteFreeAlgebraUnits`. For a field \(k\) and a monic
polynomial \(P\) over \(\mathcal O=k[[t]]\), \(B\) is `B P`
\(=\mathcal O[x]/(P)\), \(B^\flat\) is `normalization P`, the integral closure
of \(\mathcal O\) in \(E=k((t))[x]/(P)\), and `orderToNormalization P hP` is the
inclusion \(B\to B^\flat\). The invariant \(\delta\) is `delta P hP`
\(=\dim_k(B^\flat/B)\).

## Statement

`UnitsLieColengthStatement` asserts: for every field \(k\) and every monic
\(P\) over \(k[[t]]\) with \(\deg P>0\) whose generic polynomial
`genericPolynomial P` over \(k((t))\) is separable,

1. \(B^\flat\) has a basis over \(k[[t]]\) indexed by `Fin P.natDegree`;
2. for all bases `b` of \(B\) and `b'` of \(B^\flat\) over
   `CommRingCat.of (PowerSeries k)`, indexed by some `Fin n` and `Fin m`, let
   \(J\) be `FiniteFreeAlgebraUnits.groupScheme b`, the unit group scheme
   \(R_{B/\mathcal O}\mathbb G_m\), let \(J^\flat\) be
   `FiniteFreeAlgebraUnits.groupScheme b'`, and let \(J\to J^\flat\) be
   `FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)`. The Lie
   algebras are `Additive (lieKernel J (PowerSeries k))` and the same for
   \(J^\flat\), as \(k[[t]]\)-modules, and the Lie algebra map is
   `Lie.targetMapLinear` of \(J\to J^\flat\). Its cokernel has finite length
   over \(k[[t]]\), and that length is \(\delta\), as an element of `ℕ∞`.

Part 1 makes the hypotheses of part 2 satisfiable: \(B\) has the basis
\(1,x,\dots,x^{\deg P-1}\), and part 1 provides a basis of \(B^\flat\).

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010). For \(\mathfrak{gl}_n\) the regular centralizer \(J_a\) on the disc is
the unit group of the spectral order \(B\), and its Néron model \(J_a^\flat\)
of §3.8 is the unit group of the normalization \(B^\flat\) (compare
Proposition 3.8.2, printed p. 49, which describes \(J_a^\flat\) through the
normalization of the cameral cover). Corollaire 3.8.3 (printed p. 49) computes the dimension of the
local Picard group as the colength of \(\operatorname{Lie}J_a\) in
\(\operatorname{Lie}J_a^\flat\), and §3.6.3 (printed p. 46) identifies this
dimension with \(\delta=\dim_k(B^\flat/B)\). The statement records the
algebraic content of this identification for \(\mathfrak{gl}_n\): the Lie
algebra of the units of a finite free algebra is the algebra itself
(`Langlands.GroupScheme.FiniteFreeAlgebraUnits.lieCokernelEquiv`), so the
cokernel is \(B^\flat/B\), whose length over \(k[[t]]\) is its dimension over
\(k\). The separability hypothesis is the one under which the Library's
normalization statements are made; it makes \(B^\flat\) finite over
\(k[[t]]\).
