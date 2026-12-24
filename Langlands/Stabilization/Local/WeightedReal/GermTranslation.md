# Central translation and determination of the top logarithmic term

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, p. 565, use the convention
\((z\gamma)(f)=\gamma(x\mapsto f(zx))\). In the uniqueness proof on
p. 566 the term for the ambient group is compared with the evaluations
of the unshifted distribution coefficients. The same argument applies in
V.6.3, p. 568, and V.6.4, p. 569. `GermTranslationStatement` isolates
the estimate and detection of equality needed for this comparison.

Work in group coordinates for a real Lie group \(G\). The test spaces
are those of `GeometricTransfer.ArchTest`, with their locally convex
inductive limit topology. `TranslationStable` means closure under
\(f(x)\mapsto f(xz)\). It holds both for compactly supported smooth
tests and for the auxiliary tests transforming by the inverse central
character and compactly supported modulo the kernel of the projection
\(p:G\to B\). Here \(p\) is a continuous group homomorphism. For the
ordinary space take the identity projection.

Let \(a=\mathfrak a_M\) and let \(b:a\to G\) be smooth with central
values and \(b(0)=1\). This allows the central displacement
\(\exp(H_G)\) of the top term. `translateTest` then satisfies
\(T_H f(x)=f(b(H)x)\). For every continuous complex linear functional
\(d\) on the test space, \(d(T_H f)-d(f)\) is weakly zero in the sense
of V.6.1. This estimate concerns arbitrary continuous distributions,
including distributions supported on singular classes.

`TranslatedDetection` fixes Haar coordinates. Let \(\pi\) be any
continuous linear surjection from the tests onto \(X\), as for the
invariant or stable quotient, and \(D\) a subspace of its continuous
dual. Two lifts \(z,z'\) in the tensor product of logarithmic functions
with \(D\) have equal tensor germs if and only if, for every test \(f\),
\[
 H\longmapsto z(H)(\pi(T_H f))-z'(H)(\pi(T_H f))
\]
is weakly zero. Here evaluation uses `evalLift`. The scalar estimate
allows multiplication by each logarithmic factor using `LogProductStatement`.
The resulting comparison with fixed tests connects this criterion to
`GermDeterminationStatement`. It does not require translation to descend
to the quotient or a norm on \(D\).
