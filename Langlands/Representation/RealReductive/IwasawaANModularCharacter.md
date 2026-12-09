# The modular character of the Iwasawa subgroup

In \(ANK\) coordinates, let \(w(g)=\exp(\rho(H_{ANK}(g)))\) be the
Iwasawa weight. `IwasawaANModularCharacterStatement` says that the
pushforward of left Haar measure on \(AN\) by \(x\mapsto xp\) is
multiplied by \(w(p)^2\) for \(p\in AN\).

The Lie algebra of \(AN\) is the sum of the split and nilpotent Lie
algebras, embedded in the ambient real algebra. Exponentiating these
two subspaces gives the inclusion in the Lie algebra of \(AN\). The
Iwasawa Lie algebra splitting in Wallach, *Real Reductive Groups I*
(1988), §2.1.6, supplies the complementary compact subspace. The
intersection of the Lie algebras of \(AN\) and \(K\) is zero because
its exponential paths take values in the trivial group and their
derivatives at zero give the original tangent vectors.

The proof transports the modular character to the closed realization
of \(AN\) in the ambient unit group by pushing forward Haar measure.
There the modular character is \(|\det\operatorname{Ad}(p)|\), by
`IsExpLieAlgebra.modularCharacter_eq_absDetAdjoint`. The adjoint action of
\(\exp X\) for \(X\in\mathfrak a\) fixes \(\mathfrak a\) and acts on an
eigenbasis of \(\operatorname{ad}X\) on \(\mathfrak n\) by the exponentials
of its eigenvalues. The determinant is therefore
\(\exp(\operatorname{tr}(\operatorname{ad}X|_{\mathfrak n}))=\exp(2\rho(X))\).
The modular character is trivial on \(N\) by continuity and conjugation
by the contracting one-parameter subgroup of \(A\). Multiplicativity
then gives the formula on \(AN\). The split and nilpotent factor
description is the one in Wallach, *Real Reductive Groups I* (1988),
§§2.1.6–2.1.7, and the weight uses the \(+\rho\) convention of §3.6.1(3).
