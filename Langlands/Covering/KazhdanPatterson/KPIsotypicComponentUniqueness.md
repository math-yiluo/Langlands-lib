# Uniqueness of the irreducible type in an isotypic subspace

For a locally compact Hausdorff totally disconnected group $G$ mapping into
the adelic cover, `IsKPL2RightTranslationIsotypic.nonempty_equiv` proves that
two irreducible representations of $G$ isotypic on the same subspace of the
quotient $L^2$ are equivalent when the first is admissible and the second is
smooth. The subspace need only satisfy the two isotypy hypotheses of
`KPAdelicDiscreteSpectrum`.

## Pairing the local images

For an invariant positive form $b$ on a common representation and two
intertwiners $f\colon V\to U$, $s\colon W\to U$, `kpMixedSmoothDual` sends
$w$ to the functional $v\mapsto b(sw,fv)$. This internal construction
extends `InvariantPositiveForm.toSmoothDual` to two images. Invariance makes
the conjugate-linear map equivariant for the smooth contragredient, and any
open subgroup fixing $w$ fixes this functional.

If one such pairing is nonzero, $f$ is injective by irreducibility. Pull back
$b$ along $f$. By admissibility, compact open cofinality and the Hermitian
identification `InvariantPositiveForm.smoothDualEquiv`, this form identifies
$V$ conjugate-linearly with its smooth dual. Composing the mixed map with the
inverse gives a linear intertwiner $W\to V$. It is nonzero by the chosen
pairing and hence bijective by irreducibility.

## The closed span

Right translations preserve the inner product by `kpL2RightTranslate`.
Choose a nonzero vector $sw$ from the second type inside the common subspace.
If the types were inequivalent, the preceding argument would place all images
of the first type inside the kernel of the continuous functional
$y\mapsto\langle sw,y\rangle$. This closed kernel would contain their closed
span and therefore $sw$ itself, contradicting positive definiteness.
