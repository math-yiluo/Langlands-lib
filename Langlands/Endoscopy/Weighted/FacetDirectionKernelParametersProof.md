# Tame parameters on a coset of the direction kernel

`directionKernelParameters` proves
[DirectionKernelParametersStatement](FacetMotionKernel.md). Suppose the
two full shifts $a,b$ are at positions $v,w$ with invariant displacement
$w-v$, and $x$ has the prescribed shifted reduction and transports
every pair in the direction relation. The required domain of the
parameters is the whole coset

$$
\{y\mid x^{-1}y\in M.\mathrm{directionKernel}(t,a)\}.
$$

Writing $A$ and $B$ for the images of $a$ and $b$, the proof uses
the translation $AB^{-1}$ to send an integral section with generic
point $g$ to $B^{-1}gA$. Invariance of the displacement gives
[tame rationality and integral Galois corrections](FacetMotionParameterShift.md)
for this translation. The full shift at $v$ supplies the root equalities
for an ordinary shift there. With the given rank and characteristic
bounds, `OriginFibre.parameter_detection` now applies to the
[translated origin chart](FacetOriginParametersProof.md).

We apply `direction_parameters_of_detection` to this tangent test and the
given transport and reduction data for $x$. The
[transport equations](FacetMotionParameterFibre.md) cut out a smooth
quotient of the coordinate algebra. Its residue class through the section
above $x$ maps exactly to the displayed coset. The
[tangent test descends](FacetMotionParameters.md) to this quotient, so
[Henselian parameter selection](../../CommutativeAlgebra/HenselianParametersProof.md)
applies there. This supplies the finite family of tame functions used
for the coordinates and their first-order estimates. The construction
works independently of the Galois stability hypothesis on the coset.
