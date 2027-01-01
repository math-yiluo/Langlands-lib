# The central torus and the abelianization

The proof of Lemma 6.1.4 and the introduction to Lemma 6.1.6 in
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), pp. 1278–1279
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`),
use the connected central torus $Z_M^\circ$ of a twisted Levi $M$.
`LeviCentralTorusStatement` separates this algebraic input from the inner
twist and the weight calculation.

For a connected reductive $M$ over an arbitrary field $F$, the statement
asserts existence of a largest central subtorus $z:Z\to M$. It identifies
any such torus as the geometric solvable radical and asserts that it remains
the largest central subtorus after field extension. The theorem
`Langlands.GroupScheme.reductiveRadicalCenter` then identifies its image
over an algebraic closure with the reduced identity component of the
scheme-theoretic centre. This specifies the torus convention in positive
characteristic, where the centre can have infinitesimal structure.

The inclusion factors uniquely through every maximal torus $S$ of $M$,
and $Z$ splits over every splitting field of $S$. For every torus quotient
$q:M\to A$ by $M_{\mathrm{der}}$, the composite $Z\to A$ is an isogeny
in the finite, flat, surjective sense. This reflects the description of
$A$ as the quotient of the radical by its finite intersection with the
derived group in `ReductiveCocenterRadicalQuotientStatement` and
`ReductiveRadicalDerivedProductStatement`. Over any splitting field of
$Z$, the statement gives splitting of $A$ and injectivity with finite
cokernel for the actual character pullback
$X^*(A)\to X^*(Z)$. A given weight of $Z$ may lie outside its image.

For a twisted Levi inclusion $i:M\to G$, the last clause identifies the
whole centralizer $C_G(iZ)$ with the subgroup represented by $i$. This is
the identification used in the proof of Lemma 6.1.4. It applies over $F$
even when a parabolic with this Levi exists only over an extension.
