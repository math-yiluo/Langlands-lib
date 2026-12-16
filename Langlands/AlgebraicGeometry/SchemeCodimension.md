# Codimension under flat pullback

Ngô, *Le lemme fondamental pour les algèbres de Lie*,
`ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
Proposition 5.7.2 on pp. 103–104 and §7.8.2 on p. 133, uses a bound for
one fixed index on the Hitchin base to control the least bad index on the
pointed anisotropic locus. This module states two general lemmas for that
passage.

`Langlands.AlgebraicGeometry.schemeCodim` takes the infimum of
`Order.coheight x` over all scheme points of a set. This is the local
ring dimension by `AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`.
For a locally closed stratum the set includes its generic points. In
particular, taking only closed points in this definition could give a
wrong answer. The value lies in $\mathbb N\cup\{\infty\}$ and is
$\infty$ for the empty set.

`FlatCodimensionStatement` states that for any flat $p:P\to X$ the
coheight of $x\in P$ is at least the coheight of $p(x)$. It also states
$\operatorname{codim}_X S\le\operatorname{codim}_P T$ for any
$T\subseteq p^{-1}(S)$. The reason is that `AlgebraicGeometry.Flat.generalizingMap`
lifts generalizations, so every finite strict chain of generalizations
of the image point lifts to one of the same length from the given point.
The infimum then gives the set inequality.

`UniformFlatCodimensionStatement` allows the two schemes and the flat map
to vary over an arbitrary parameter type with an integer degree function.
For each natural index $i$ it assumes an eventual codimension bound $i$
for the locus on the target as the degree tends to infinity. The locus of
index $i$ on the source must be contained in its inverse image. For every
$b$ the conclusion gives one natural threshold after which all indices up
to and including $b$ satisfy the bound on the source. Equivalently every
index violating the bound is then greater than $b$. Both formulations
are included. One takes the maximum of the finitely many thresholds and
uses the flat inequality. No bad index has to exist.

For Ngô's application one needs the actual strata, flatness of the
pointed projection restricted to the anisotropic open, and the unpointed
large-degree estimate. The statements do not establish those inputs or
the all-degree conjecture of §7.8.1. This file gives the definition and
statements without proofs.
