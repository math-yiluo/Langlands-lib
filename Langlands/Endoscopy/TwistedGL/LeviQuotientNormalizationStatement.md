# The normalization on the standard module of the outer Levi

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §1.9, p. 28, defines the isomorphism on the inducing representation
using a Whittaker functional on its standard module. The explanation of the
right rectangle in §3.4, pp. 72–73, applies this definition when the Levi
is a product of general linear groups.

Write $Y_i$ for the real twisted product of the blocks $\delta_{ij}$ at
the exponents $v_{ij}$ in row $i$ (`refinedBlocks`). For intertwining maps
$q_i:Y_i\to J_i$ put $Q=\bigotimes_i q_i$. If $X$ is a block family, let
$X'$ be its permuted pinned twist with permutation $\sigma$. For block
equivalences $a:X'\to X$, write $L_X(a)$ for `leviIdentification`, the
resulting endomorphism of the original tensor including the two
reindexings.

`IsNormalizedLeviQuotient` on a given family $b:J'\to J$ requires a family
$a:Y'\to Y$ with `IsLeviNormalized` on $Y$ such that

$$ Q L_Y(a)=L_J(b) Q. $$

The condition is internal to the outer Levi. It does not mention the
individual identifications of the $\delta_{ij}$ or any operator on an
induction to the ambient group. The input maps $q_i$ need not be canonical.
For the application they are the row projections to the Langlands
quotients. The equality specifies descent with respect to those maps.

`LeviQuotientNormalizationStatement` assumes positive total rank, a
continuous field involution preserving the additive character, irreducible
admissible tempered $\delta_{ij}$, weakly decreasing real exponents in each
row and surjective $q_i$. Any two normalized families $b,b'$ give the same
tensor map from the twisted and permuted quotient to the original quotient.
Thus for the same self-dual measure the predicates `IsTwistedValue` at
zero agree on every proposed operator. The intended reason is that the
row standard modules have scalar endomorphisms and Whittaker lines, so
`LeviTensorNormalizationStatement` gives uniqueness on their tensor.
Surjectivity of $Q$ then gives uniqueness on the quotient. The statement
concerns independence of choices and leaves existence and the proof of
uniqueness separate.
