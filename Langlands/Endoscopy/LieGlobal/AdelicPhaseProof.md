# Proof of the adelic quadratic Fourier identity

`adelicPhase` proves [the integral identity](AdelicPhase.md) associated
with the product of Weil constants in Waldspurger, *Le lemme fondamental
implique le transfert* (1997), §10.11, p. 229.

## Integrability and translated tests

Use the rational row lattice and its compact quotient. For a continuous
function with bounded finite support in a fractional lattice and rapid
archimedean decay (`IsRowDominated`), periodize its norm. The resulting
function on the quotient is continuous and integrable. Unfolding its
nonnegative integral proves `integrable_row`. This applies to the Fourier
transform by `fourierTransform_properties`. Composition with right
multiplication by \(B\) preserves integrability. Both phases have norm
one.

To sum a test translated by \(x\), `row_shift` evaluates the Fourier
series of its periodization at \(-x\). The coefficient at the negative
of a rational row \(C\) is the positive Fourier transform at \(C\).
Negating the index thus gives the multiplier \(\psi(xC^t)\).
These arguments extend the rational-field calculations in
[`HermitianPlaneDual`](../../Global/HermitianPlaneDual.md) and
[`HermitianShiftPoisson`](../../Global/HermitianShiftPoisson.md)
to an arbitrary number field and standard character.

`modulated_shift` first multiplies \(f\) by the character
\(y\mapsto\psi(yt^t)\). This preserves the domination bound. The new
Fourier transform is the old one evaluated at the argument plus \(t\),
so absolute summability at rational arguments follows from the bound
on the periodization of the original Fourier transform.

## Rational change of frequency

Take \(t=xB\). The test now summed on the lattice is
\(y\mapsto f(y-x)b(y-x,x)\). Translating under the Fourier integral
shows that its transform for \(b\) at \(C\) is the ordinary transform
of the modulated test at \(CB\), times \(\psi(x(CB)^t)\).
Right multiplication by \(B\) permutes the rational rows, so the
shifted identity yields Poisson summation for this test.

The polarization identity \(q(x+y)=q(x)q(y)b(x,y)\) follows from
symmetry of \(B\). On rational rows the half form is rational, hence
\(q=1\). These are the hypotheses for
[`integral_quadraticPhase_fourier`](../../Global/QuadraticPhasePoisson.md)
with the row fundamental domain. Applying that result gives the asserted
equality with the inverse phase on the original test.
