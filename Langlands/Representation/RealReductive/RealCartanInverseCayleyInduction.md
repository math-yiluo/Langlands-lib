# The inner split line of an inverse Cayley transform

Let \(S\) be a parabolic whose split component is the split part of a
\(\theta\)-stable Cartan. Let \(P\) be a parabolic whose split component
is the kernel of a normalized real root on that split part.
`splitPart_le_of_inverseCayley` proves the inclusion of the two split
components. `RealCartanRootTriple.corootInSplitPart` gives the coroot
as a vector in the split component of \(S\).

`RealCartanRootTriple.zeroLeviParabolic_splitPart_eq_corootSpan` identifies
the split component of the relative parabolic in the zero Levi of \(P\)
with the real line through the coroot. Every vector in the smaller split
component commutes with the negative root vector. Invariance of the
regular trace form then makes the bracket of the two root vectors
orthogonal to that component. Positivity of the involution trace form
makes the split projection of the coroot zero. The relative dimension
formula and the dimension drop of an inverse Cayley transform give
dimension one, so the nonzero coroot spans the relative split component.

`RealCartanRootTriple.zeroLeviParabolicInnerParameter_eq_zero_of_coroot`
uses the spanning formula to show that an induction exponent vanishing
on the coroot restricts to zero on the relative split component.

These are consequences of the single inverse Cayley step in Shelstad,
*Orbital integrals, endoscopic groups and L-indistinguishability for
real groups*, §3.7. The trace and dimension arguments describe the
parameter restriction for induction in stages across that step.
