# Proof of the individual defect criterion

`twistedDefect` proves [TwistedDefectStatement](TwistedDefect.md) for a
fixed comparison with `GeometricRows`, the two local induction hypotheses
and the indicated germ expansions. Write $\Delta=I^{\mathcal E}-I$ for
the difference of the descended endoscopic and ordinary integral maps.

## Obtaining the patched class

`bounds_of_rows` constructs `BoundData` with exactly the target labels
of the given matching. At each ordinary level,
[`twistedNormalization`](TwistedNormalizationProof.md) supplies
equisingularity and identifies the logarithmic integral with the hull
integral because the volume factor is one. On the endoscopic side,
[`twistedParameters`](TwistedParametersProof.md) supplies compatibility
with clopen cutoffs, and [`twistedStableBound`](TwistedStableBoundProof.md)
controls the compact auxiliary rows. These rows enter the compact link.
The individual defects themselves use the stable rows `C.stable` of the
original comparison.

The hull weight, convergence, linearity and support conclusions of
[`twistedArthur`](TwistedArthurProof.md) give the ordinary integral
hypotheses of [`twistedBounds`](TwistedBoundsProof.md). Taking the
identity map on the Levi parameter space in its last conclusion gives
the exterior equality. Use `twistedDimension` at both centres to
specialize the germ expansions. With the induction hypotheses,
[`twistedPatching`](TwistedPatchingProof.md) now gives uniqueness on
common regular points, evaluation on each fibre and the finite height
sum on geometric distributions.

## A single Levi datum

Put $d$ in coordinate $i$ of a tuple of stable geometric distributions
and zero in every other coordinate. Its transfer is $T_i d$, the value
of `singleTransfer`. The image condition `C.E.image` makes it geometric.
By `C.descends`, [`endoscopicIntegral_transfer`](Weighted/WeightedQuotientProof.md)
and `weightedFamilySum_single`, the descended endoscopic integral on
$T_i d$ is the individual endoscopic integral on $d$. Subtracting the
ordinary integral yields $D_i(d,f)=\Delta(T_i d,f)$.

Suppose $d$ is supported over $y$. The transpose of the cutoff-compatible
test transfer preserves support over the singleton $\{y\}$.
[`sourceOver_eq`](../../Endoscopy/GeometricTransfer/SemisimpleSupport.md)
uses the Jordan parameter and the orbit representatives to identify
this support with `sourceOver` the semisimple fibre. Evaluation at its
height therefore gives, for every admissible test $f$,

$$
 (T_i d)\bigl(\epsilon(f)_{H(y)}\bigr)=\Delta(T_i d,f)=D_i(d,f).
$$

## Detecting the kernel

If $\epsilon(f)=0$, the finite sum of height functionals evaluates to
zero on this class. Thus $\Delta(\delta,f)=0$ for every geometric
$\delta$. Apply this equality to $T_i d$ to deduce every individual
identity, then restrict to inputs over labels of common regular points.

Conversely, for each common regular point $p$, lift its normalized
evaluation $\delta_p$ to a tuple supported over its label by
[`twistedLift`](TwistedLiftProof.md). Expanding the transfer gives

$$
 \Delta(\delta_p,f)=\Delta\left(\sum_i T_i d_i,f\right)
                   =\sum_i D_i(d_i,f)=0.
$$

The restricted identities apply to every $d_i$ in this lift. The zero
almost compact class thus has all the prescribed common regular values.
Uniqueness identifies it with $\epsilon(f)$, closing the chain of
implications for the three kernel criteria.
