# Adelic scheme kernels of the norm-multiplier slice maps

Let \(f\colon G\to H\) be a homomorphism from a rational similitude group
scheme to an affine group scheme. Suppose a character of \(H\) pulls back
to the multiplier of \(G\). All adelic points of \(\ker f\) have multiplier
norm one and therefore give points of the real-times-finite adelic slice.
`adelicKernelSliceEquiv` identifies \((\ker f)(\mathbb A_{\mathbb Q})\), with
its regular-function point topology, with the kernel of `sliceMapOfCharacter`
with codomain restricted to its image.

The proof uses the closed immersion of the scheme kernel into \(G\) and its
embedding on adelic points. `kernelPointsEquiv` gives the pointwise kernel,
and `characterNormOneSliceEquiv` supplies the topological identification with
the slice. In `map_rationalSubgroup_adelicKernelSliceEquiv`, naturality of the
rational diagonal gives one inclusion. For the other, a rational point
whose diagonal lies in the slice kernel has trivial image under \(f\) by
injectivity of the target rational diagonal. The pointwise kernel equivalence
then lifts that rational point to \((\ker f)(\mathbb Q)\).

The two specialized equivalences apply this construction to the original and
twisted norm-multiplier maps. Their scheme kernels have the special unitary
point descriptions from `restrictedNormMultiplierKernelPointsEquiv` in
`SimilitudeNormMultiplierHom`. The specialized rational subgroup identities
identify the counting quotient in each Weil factorization with the principal
rational quotient of the respective adelic scheme kernel.
