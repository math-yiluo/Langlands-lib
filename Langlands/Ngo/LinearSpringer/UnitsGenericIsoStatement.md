# `J → J♭` is an isomorphism over the generic point of the disc

The module `Langlands.Ngo.LinearSpringer.UnitsGenericIsoStatement` states
`UnitsGenericIsoStatement`: for \(\mathfrak{gl}_n\), the regular centralizer
\(J_a\) and its Néron model \(J_a^\flat\) agree over the generic point of the
disc. In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §3.8 (printed p. 48), the Néron model \(J_a^\flat\) has the
same generic fibre as \(J_a\) and the canonical homomorphism
\(J_a\to J_a^\flat\) induces the identity on generic fibres; Lemme 3.8.1 and
Corollaire 3.8.3 (printed pp. 48–49) compare local Picard groups through this
homomorphism. For \(\mathfrak{gl}_n\), §3.6 (printed p. 46) describes \(J_a\) and
\(J_a^\flat\) as unit groups.

## Setting

Let \(k\) be a field and \(P\) a monic polynomial of positive degree over
\(k[[t]]\) whose image over \(k((t))\) is separable (`genericPolynomial P`).
The module `Langlands.Ngo.LinearSpringer.SpectralOrder` defines the spectral
order `B P` \(=k[[t]][x]/(P)\), its normalization `normalization P`
\(=B^\flat\) and the inclusion `orderToNormalization P hP` \(:B\to B^\flat\).

For finite bases `b` of \(B\) and `b'` of \(B^\flat\) over
`CommRingCat.of (PowerSeries k)`, `FiniteFreeAlgebraUnits.groupScheme b` and
`FiniteFreeAlgebraUnits.groupScheme b'` are the unit group schemes
\(J=R_{B/k[[t]]}\mathbb G_m\) and \(J^\flat=R_{B^\flat/k[[t]]}\mathbb G_m\)
over \(\operatorname{Spec}k[[t]]\), and
`FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)` (module
`Langlands.GroupScheme.FiniteFreeAlgebraUnitsQuotient`) is the homomorphism
\(J\to J^\flat\) induced by \(B\to B^\flat\).

## Statement

For all such \(k,P,b,b'\), the image of \(J\to J^\flat\) under
`GroupScheme.baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))`,
the base change of group schemes along
\(\operatorname{Spec}k((t))\to\operatorname{Spec}k[[t]]\), is an isomorphism.

This is the generic-isomorphism hypothesis of
`Langlands.GroupScheme.Loop.PicardKernelStatement`, written with the same base
change functor and base map.

## Relation to the source

For the unit groups of \(B\) and \(B^\flat\), the identity on generic fibres
amounts to \(k((t))\otimes B=k((t))\otimes B^\flat\): the separability of the
generic characteristic polynomial makes \(k((t))\otimes B\) a finite étale,
hence normal, \(k((t))\)-algebra, so the normalization does not change it. The
statement records this for the explicit models over \(k[[t]]\), for any field
\(k\). The module states the result and does not prove it.
