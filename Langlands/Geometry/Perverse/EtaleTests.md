# Finite étale descent of the affine test condition

`Tested ι w X` combines three conditions on an arithmetic complex.
It is perverse, its realization is mixed, and the compactly supported
degree-zero cohomology of that realization on every affine étale test
has weights at most $w$. This is an auxiliary condition for the
compact-support version of the criterion in BBD, *Faisceaux pervers*,
§5.2. The weight bound on the complex itself is not assumed.

The condition is invariant under isomorphism and is preserved by
étale pullback. The latter follows by composition of tests, compatibility
of pullback with realization, and preservation of the heart and of
mixedness. For a subobject in the heart, mixedness follows by
`ArithmeticMixed.of_mono`. The cokernel is perverse, so on every test
its compactly supported cohomology in degree $-1$ vanishes by
`testVanishing`. The exact sequence therefore gives the test bound
on the subobject by `onTests_first`.

For a finite étale surjection $p$, `heartOfCover` first descends the
heart condition. Integral surjective pullback reflects the upper bound
by stalks. For the lower bound apply this to the Verdier dual and use
étale purity. The unit embeds $A$ into $p_*p^*A$ by `etaleUnit`.
If $p^*A$ satisfies the three conditions then the target is mixed.
Properness identifies the realized direct image with the compact
direct image, so `onTestsAffineShriek` gives the test bound on the
target. The subobject argument now proves `Tested.of_cover`.

Finally `Tested.shriek` applies `affineShriekBound` to such an object
given the upper perverse bound on its compact image and the detection
criterion on the base.
