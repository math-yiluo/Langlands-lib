# Smooth nonnegative matching tests at split archimedean places

At a split archimedean place, cyclic automorphic induction compares orbital
integrals on \(G=\mathrm{GL}_{md}(F)\) with those on \(H=\mathrm{GL}_m(E)\),
\(E\cong F^d\), by ordinary parabolic descent to the standard Levi
\(\mathrm{GL}_m(F)^d\) (Henniart and Herb, *Automorphic Induction for GL(n)
(over Local Nonarchimedean Fields)*, §7.7). The module
`Langlands.BaseChange.CyclicInductionArchimedeanMatching` proves that every
continuous compactly supported test \(\varphi\) on \(G\) has a matching test on
\(H\). The trace formula and the construction of global tests with nonzero trace
need more: the matching test of a smooth test must be smooth, and that of a
nonnegative test must be nonnegative and positive where \(\varphi\) is. This
module proves these properties for the matching test given by the descended
constant term.

## Regular descent

Let \(A\) be \(\mathbb R\) or \(\mathbb C\) (an `RCLike` field), \(B\) a block
shape of \(n\), \(M\) its Levi, \(\delta_P^{1/2}\) the archimedean half modulus
`archimedeanLeviHalfModulus`, and \(\mu_G,\mu_M\) measures on
\(\mathrm{GL}_n(A)\) and \(M\).

`ArchimedeanRegularParabolicDescentStatement B μG μM` asserts a map \(T\) from
continuous compactly supported tests on \(\mathrm{GL}_n(A)\) to tests on \(M\)
with three properties.

1. \(T\) satisfies the descent identity of
   `ArchimedeanParabolicOrbitalDescentStatement`: for \(d\in M\) regular
   semisimple in \(\mathrm{GL}_n(A)\) and compatible quotient measures,
   \(|N_{A/\mathbb R}(D_{G/M}(d))|^{1/2}\,O_G(d,f)=O_M(d,Tf)\).
2. If \(f\) is smooth (`ContMDiff` for the matrix model
   `Archimedean.matrixModel A n`), then the extension by zero
   `leviExtension B (T f)` is smooth on the open set `leviUnitTuples B` of
   tuples of invertible blocks.
3. If \(f\) takes nonnegative real values, then so does \(Tf\), and
   \(\operatorname{Re}(Tf)(x)>0\) whenever \(\operatorname{Re} f(x)>0\) for
   \(x\in M\) embedded in \(\mathrm{GL}_n(A)\).

`archimedeanRegularParabolicDescent_of_constantTerm` derives this statement from
`ArchimedeanParabolicConstantTermDescentStatement` for a compact subgroup \(K\)
and a measure \(\mu_X\) on \(U\times K\) that is finite on compacts and positive
on nonempty open sets. There \(Tf=c\,\delta_P^{1/2}\int_{U\times K}
f(k^{-1}muk)\,d\mu_X\) with \(c>0\). So \(Tf\) is \(c\) times
`continuousParabolicConstantTerm` with the weight \(\delta_P^{1/2}\). The three
properties then come from
`contDiffOn_leviExtension_continuousParabolicConstantTerm` together with
`contDiffOn_leviExtension_halfModulus`, from
`continuousParabolicConstantTerm_nonneg`, and from
`continuousParabolicConstantTerm_re_pos`, all in
`Langlands.BaseChange.SmoothParabolicConstantTerm`. The weight is positive by
`archimedeanLeviHalfModulus_pos`.

`realArchimedeanRegularParabolicDescent` and
`complexArchimedeanRegularParabolicDescent` prove the statement for all Haar
measures \(\mu_G,\mu_M\). They apply the above to
`realArchimedeanParabolicConstantTermDescent` and
`complexArchimedeanParabolicConstantTermDescent` with \(K\) the orthogonal or
unitary group and \(\mu_X\) the product of Haar measures on \(U\) and \(K\).

## Split matching

Let \(F\) be a topological field with a continuous ring isomorphism
\(a\colon F\to A\) with continuous inverse, and \(e\colon E\to F^d\) an
\(F\)-algebra isomorphism, continuous in both directions.
`cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he'` is the resulting
topological group isomorphism of \(\mathrm{GL}_m(E)\) with the Levi
\(\mathrm{GL}_m(A)^d\) of the block shape `cyclicInductionSplitBlockShape m d hm`.
It applies \(e\) entrywise, splits into blocks, and then applies \(a\)
entrywise.

`CyclicInductionSmoothSplitArchimedeanMatchingStatement hm a ha ha' e he he' b ϖ Δ`
asserts the following for all Haar measures \(\mu_G\) on \(G\) and \(\mu_H\) on
\(H\). Every continuous compactly supported \(\varphi\) on \(G\) has a
continuous compactly supported \(f\) on \(H\) that is a weighted transfer match
(`AreWeightedTransferMatching`) for the embedding
`algebraRestrictionEmbedding b m`, the character \(\varpi\) and the factor
\(\Delta\). Moreover:

- if \(\varphi\circ k^{-1}\) is smooth on \(\mathrm{GL}_{md}(A)\), where \(k\)
  applies \(a\) entrywise, then \(f\) read in the coordinates of
  `cyclicInductionArchimedeanLeviEquiv` has a smooth extension by zero on the
  invertible block tuples;
- if \(\varphi\) takes nonnegative real values, then so does \(f\), and
  \(\operatorname{Re} f(h)>0\) whenever
  \(\operatorname{Re}\varphi(\iota h)>0\), for \(\iota\) the restriction
  embedding.

`cyclicInductionSmoothSplitArchimedeanMatching` proves this statement under the
hypotheses of `cyclicInductionSplitArchimedeanMatching`, except that the descent
hypothesis is `ArchimedeanRegularParabolicDescentStatement` for the split block
shape and all Haar measures. These hypotheses are a cyclic shift splitting, a unit
eigenvector \(e_0\) of the generator with eigenvalue \((-1)^{m(d-1)}\), the
absolute value of the norm through \(a\), and trivial characters \(\kappa\) and
\(\varpi\). The proof conjugates \(\iota(H)\) into the standard Levi by an
element \(x\) (`exists_conj_algebraRestrictionEmbedding_splitLevi`). Then
\(e_G=k\circ\operatorname{conj}(x^{-1})\) carries \(\iota\) to the Levi
embedding through \(e_H\) = `cyclicInductionArchimedeanLeviEquiv`. The split
factor identity `algebraInductionTransferFactor_splitLevi_of_trivial` gives the
discriminant factor. The matching test is
\(f=T(\varphi\circ e_G^{-1})\circ e_H\), and the matching follows from the
descent identity of \(T\) by transport of orbital integrals along \(e_G\) and
\(e_H\), as in `cyclicInductionSplitArchimedeanMatching`. The function
\(\varphi\circ e_G^{-1}\) is \(\varphi\circ k^{-1}\) composed with conjugation by
\(k(x)\), which is smooth on the Lie group \(\mathrm{GL}_{md}(A)\). Since
\(e_G(\iota h)\) is the Levi embedding of \(e_H(h)\), the value of
\(\varphi\circ e_G^{-1}\) at that point is \(\varphi(\iota h)\). The three
properties of \(T\) therefore give those of \(f\).

## Infinite places

Let \(p\) be an infinite place of a number field \(K\), \(L/K\) cyclic of
degree \(d\) with generator \(\sigma\), and
\(e\colon K_p\otimes_K L\to K_p^d\) an algebra isomorphism that carries
\(1\otimes\sigma\) (`tensorFactorAut`) to the cyclic shift.
`cyclicInductionRealPlaceSmoothMatching` (for \(p\) real) and
`cyclicInductionComplexPlaceSmoothMatching` (for \(p\) complex) prove
`CyclicInductionSmoothSplitArchimedeanMatchingStatement`. The setting is the
base-changed basis, the local factor `cyclicInductionPlaceFactor` of a unitary
Hecke character \(\chi\) with trivial infinity component, a nonzero
\(e_0\in L\) with \(\sigma e_0=(-1)^{m(d-1)}e_0\), and a trivial character
\(\varpi\). Here \(a\) is `Completion.ringEquivRealOfIsReal` or
`Completion.ringEquivComplexOfIsComplex`, and the continuity of \(e\) comes from
the module topology. As in `cyclicInductionInfinitePlaceMatching`, the local
character of \(\chi\) is trivial. The place absolute value is the absolute value
of \(N_{A/\mathbb R}\circ a\), because \(a\) is an isometry and the multiplicity
of a complex place is \(2\).
