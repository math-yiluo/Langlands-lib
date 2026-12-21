# Simultaneous absolute convergence and the product integral

Let $a:P\to Q$, $b:Q\to S$ and $w:P\to S$ be smooth Weyl lifts.
Assume the quotient measures are Borel, finite on compact sets, and
satisfy the translation and conjugation laws `MeasureLaw`. Suppose
each quotient has opposite representatives and `a.NoCancellation b`
holds. Then `exists_common_convergence` gives a nonempty open set of
source parameters containing a translate of the positive chamber.
On this open set, $\nu$, $a\nu$, and $\nu$ lie in the respective
interiors of absolute scalar convergence for $a,b,w$.

## The estimate

For each lift, `inversionCone c` imposes
$\operatorname{Re}\nu(H_\alpha)>c$ only for its reversed roots.
Here $H_\alpha$ is the trace-dual vector. Its uniqueness, finiteness
of the inversion set and continuity of evaluation prove openness.

Take the constant $A$ from `exists_integrable_weight_of_contracted`
in `ArchimedeanWeylConvergence`. Let $D$ be trace-dual to $(A-1)\rho$
and $N$ trace-dual to $\operatorname{Re}\nu-(A-1)\rho$. Symmetry gives
$$
  \alpha(N)=\operatorname{Re}\nu(H_\alpha)-\alpha(D).
$$
Bound $\alpha(D)$ above by a common $c$ over the finite inversion set.
On `inversionCone c` the direction $N$ therefore contracts the opposite
representatives by `contracts_of_inversions`. The scalar weight is
integrable, and openness gives membership in the convergence interior.

Intersect the cones for $a$ and $w$ with the inverse image of the cone
for $b$ under `a.parameterEquiv`. The maximum of the three constants
suffices on all positive source roots by `parameter_gt_of_noCancellation`.
The ray from `eventually_mem_positiveConeTranslate` gives nonemptiness.

## Operators

For unitary inducing data `initialOperator` is the smooth integral
operator on the absolute scalar convergence set. A zero value elsewhere
makes the indexing total and has no continuation meaning.
Given product data, s-finite factor measures and a measure preserving
product chart, `Product.initial_eq_join` proves the simultaneous
integral formulas and their equality on **all** smooth sections on a
nonempty open set. The formula uses `Product.eq_align_comp`, so it includes
the zero Levi action correcting the representative of $w$.

`Product.eq_join_of_continuation` assumes the two intermediate
admissibility conditions of `ArchimedeanGallery`, meromorphy of the
three families tested in fixed pictures, and agreement with the respective
integrals on the part of each regular domain lying in its own convergence
interior. The middle family is indexed by the source parameter with
exponent $a\nu$. Applying `Product.eq_join_of_integrals` to the common
open set gives equality on compact-finite inputs throughout the
intersection of the three regular domains. This argument leaves
construction of the continuations and specialization at singular
parameters separate.
