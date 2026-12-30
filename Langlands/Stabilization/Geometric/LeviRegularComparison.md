# Comparing regular stable sums by local counts and measures

Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
uses the ordinary orbital normalization (1.4), stable sum (1.6) and
induction (1.7). `LeviRegularComparisonStatement` gives a criterion for
proportionality of two such sums under induction.

Use the statements on stable Levi images, regular conjugators, separation
of ordinary orbits, rational conjugacy along the radical, strongly regular
radical translates, radical cells, regular matching and local factors.
Also assume the conjugacy and parabolic conjugacy measure statements,
the single-orbit result, the orbital scale and measured fibre criteria.
Let $I$ have integration data $D$ and let $C$ realize the normalized
constant term on **all** components. Assume the invariant adjoint
identity, smooth approximation on the Levi, smoothness and compact support
modulo the center of its tests, and regular normalization on both sides.

Fix a regular stable Levi class $\delta$ with at least one lift mapping
into a given ambient regular stable class $\epsilon$ (`MeetsAmbient`).
For an ordinary orbit $b$ of $\delta$ and a lift $x$ at global index $i$,
let $a$ be the image of $x$ under the Levi inclusion. `LiftScale` at $l$
means that some member of $\epsilon$ matches $b$ at $(x,a)$ in the sense
of `OrbitMatch` and satisfies the measure and basis comparison `OrbitScale`
there at $l$. There is a unique nonzero $k_b$ such that for every lift of
$b$ the comparison `LiftScale` holds precisely at $l=k_b$.

For $l\in\mathbb C$ the identity
$$
 S_M(\delta,g) = l S_G(\epsilon,f)
$$
for every pair $(f,g)$ related by `I.constantTerm` is equivalent to both
of the following conditions.

* At each place, the sets of distinct projections of the ordinary orbits
  in $\delta$ and $\epsilon$ have the same cardinality (`EqualOrbitCounts`).
* For every $b$ there is one lift at which `LiftScale` holds at $l$.

Finally take a family of source classes on which vanishing of all regular
stable sums implies stable nullity. Suppose that for each member there is
an ambient class it meets and a scalar for which both conditions hold.
Then `I.StableRestriction p` is equivalent to `I.SupportedAt p` for every
part $p$. Existence of these ambient classes, equality of the counts and
agreement of the measured scalars are separate hypotheses of this last
implication.
