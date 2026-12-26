# Proof of the spherical spectral criterion

`Langlands.Endoscopy.Transfer.Spherical.spectralCriterion` proves
[`SpectralCriterionStatement`](SpectralCriterion.md). It applies
`spectralCriterionOfMatching`, which derives the criterion from `MatchingStatement`
and `SphericalTestsStatement`, to the theorems `Langlands.Endoscopy.Transfer.matching`
of [MatchingProof](MatchingProof.md) and
`Langlands.Endoscopy.Transfer.Spherical.sphericalTests` of
[SphericalProof](SphericalProof.md). The rest of this page describes the proof of
`spectralCriterionOfMatching`. Fix the data of the statement, write $P,Q$ for the
normalized source and stable test spaces and $[\;]$ for their maps to the
orbital-integral quotients.

## Matching by classes and by distributions

By the equivalence for a fixed pair of tests in `MatchingStatement`, `Matches B f g`
holds exactly when, at every
ambient-regular row $\delta$, the normalized stable orbital integral of $g$ equals the
normalized source row of $f$ for the matching `B.matching hc kc R`. The auxiliary
`quotientCriterion` turns these row equations into $T[f]=[g]$. Geometric transfer
(`Matching.IsTransfer`) says that evaluating $T[f]$ at a row gives the source row of
$f$, so the row equations say that $T[f]$ and $[g]$ have equal evaluations at all
rows. Determination then gives $T[f]=[g]$ through `Matching.Determines.eq_of_eval_eq`
of [TransferDescent](../SimultaneousTransfer/TransferDescent.md). Conversely, equal
classes have equal evaluations.

The family $(d_z)$ separates points of the stable quotient, so $T[f]=[g]$ holds exactly
when $d_z(T[f]-[g])=0$ for all $z$, that is, by linearity, when
$d_z(T[f])=d_z([g])$ for all $z$.

## The unit

`UnitMatches B U A` is `Matches B (U.test 1) A.unit`, and the second part of
`SphericalTestsStatement` gives `A.left 1 = A.unit`. The distribution criterion for the
pair `(U.test 1, A.left 1)` is the asserted equivalence, since `restrict` evaluated at
$1$ gives $d_z(T[U.test\,1])$ and $d_z([A.left\,1])$.

## A common functional

The auxiliary `factorThrough` concerns linear forms $l,r$ on $X$ and $a$ on $Y$, and
linear maps $i:X\to C$ and $j:Y\to C$ with $j$ surjective. It shows that a linear
$e:C\to\mathbb C$ with $a=e\circ j$, $l=e\circ i$ and $r=e\circ i$ exists exactly when
$l(h)=a(k)$ and $r(h)=a(k)$ for every pair with $i(h)=j(k)$. One direction is
evaluation. For the other, choose a linear section $s$ of $j$ and put $e=a\circ s$.
The pair $(h,s(i(h)))$ gives $l(h)=e(i(h))$ and $r(h)=e(i(h))$. The pair
$(0,k-s(j(k)))$ is admissible because $j(k-s(j(k)))=0$, and it gives
$a(k)=a(s(j(k)))=e(j(k))$.

With $l$, $r$ and $a$ the restrictions of $d_z\circ T$ along `U.test` and `r` and of
$d_z$ along `A.left`, this identifies `Commutes` for $d_z$ with the equalities
$d_z(T[U.test\,h])=d_z([A.left\,k])$ and $d_z(T[r\,h])=d_z([A.left\,k])$ for all pairs
with $i(h)=j(k)$. For each such pair, `Compatible B U A r i j` asks for
`A.left k = A.right k` together with `Matches B (U.test h) (A.left k)` and
`Matches B (r h) (A.left k)`. By the distribution criterion the two matches are these
equalities for all $z$. Exchanging the quantifiers over $z$ and over pairs gives the
fourth assertion.

## Linear lift and kernel

The auxiliary `factorThroughLift` takes in addition a linear $b:X\to Y$ with
$j\circ b=i$. It shows that the pairwise condition holds exactly when $a$ vanishes on
$\ker j$, $l=a\circ b$ and $r=a\circ b$. The pairs $(h,b(h))$ give the two equalities,
and for $k\in\ker j$ the pair $(0,k)$ gives $a(k)=l(0)=0$. Conversely, if $i(h)=j(k)$
then $b(h)-k\in\ker j$, so $l(h)=a(b(h))=a(k)$, and likewise for $r$. Combined with
`factorThrough` for an arbitrary functional $e$ on the stable quotient, this is the last
assertion.
