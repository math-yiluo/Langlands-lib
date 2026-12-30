# Proof of compact support on auxiliary targets

`twistedStableBound` proves
[`TwistedStableBoundStatement`](TwistedStableBound.md).

Use pairs $(d,O)$ of a stable geometric distribution and any set over
which it is supported. Keeping $O$ in the index ensures uniformity in
both arguments.

For an upper test $f$, [`twistedPerturbation`](TwistedPerturbationProof.md) gives a compact upper
Levi set $K$ controlling all the point limits in `PointInput`. Project
$K$ and choose a compact set $\Omega$ downstairs whose interior contains
its image. When $O$ misses the conjugates of $\Omega$, no upper point
projecting into the closure of $O$ is conjugate to a point of $K$.
Indeed, projection respects twisted conjugation, so such a point
would contradict `closure_avoids_conjugate`.

Apply the perturbation estimate to each singleton upper point.
All intermediate perturbed integrals vanish simultaneously near the
identity, so even with the prescribed variable coefficients the corrected
sum tends to zero off the root walls. Uniqueness of the limit on the
nontrivial approach filter puts every generator in the kernel of
evaluation at $f$. The entire span belongs to this kernel, giving
$J(d,f)=0$.

[`CompactSystem.support`](CompactWeightedProof.md) carries this estimate
through the compact Levi recursion at each node. Apply
[`StableSystem.stableSupport`](StableSupportProof.md) to the resulting
top rows and the same family of pairs.

To identify that scalar calculation with the row formed in the dual,
induct on the dimension of the node. Expand the subtraction on both
sides. Evaluation passes through the finite sum, and each evaluated
lower term agrees by induction applied to the lifted transfer of the
test. Composing with the lift at the current node proves the required
equality on stable classes. The formula criterion follows from
[`StableSystem.formula_iff`](StableThetaProof.md). The equality of
rows just proved leaves precisely the condition that the subtraction
at each node annihilate the kernel of the test projection. This
criterion uses no `PointInput`, and the support argument needs no
assumption that the kernel condition holds. Transporting the
support estimate along the given target equality and evaluating at
$(d,O)$ proves the claim for each ambient parameter.
