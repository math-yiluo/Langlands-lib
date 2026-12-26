# A Levi orbital measure on the ambient height subgroup

For the induction of measured orbital integrals in J. Arthur, *A stable
trace formula I. General expansions*, §1, pp. 18–19, (1.4), and §2,
pp. 30–34, the source measure is given on a centralizer quotient. To
integrate it together with a radical one needs a measure on the Levi
inside the ambient height group. This construction works for abstract
groups $L,M$ and a homomorphism $e:L\to M$. In the intended application
$L$ is the source height group and $M$ is the Levi in the target height
group. All topological hypotheses are explicit in the lemmas.

`OrbitalLift.QuotientMeasure.onLevi` takes the image of the given measure
under $[t]\mapsto t^{-1}xt$, then under $e$. The argument uses the
measurable embedding conclusion of `ConjugacyMeasureStatement`, applied
with zero comparison measure. Measurability of $e$ suffices for the image
measure to be nonzero. For a measurable embedding $e$, almost every point
is conjugate to $e(x)$, as is seen on quotient representatives.
`onLevi_eval` pulls the integral back twice. The resulting equality to the
original orbital integral requires agreement of functions only at
conjugates of $x$.

Suppose the conjugation action of each element of $M$ on the image is
induced by an element of $L$. In `onLevi_invariant` the conjugation map
then commutes with the composite orbit map up to a right translation on
the centralizer quotient. The supplied quotient measure is invariant
under this translation.

For `image_finite_of_tests`, suppose that at each point of $L$ there is
a complex test continuous and nonzero there with absolutely convergent
orbital integral. The image measure integrates this test. The set where
the norm of the test is at least half its norm at the point is a
neighborhood of finite measure. Local finiteness therefore gives
finiteness on compact sets. For a closed embedding into a Hausdorff
group, compact sets have compact preimages, which proves `onLevi_finite`.
The existence of tests and the hypotheses on the embedding are separate
from this measure comparison.
