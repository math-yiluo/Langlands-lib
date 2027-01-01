# Weight bounds from compact integrals with Fourier phases

Let \(p:Y=X\times\mathbb A^1\to X\) be the projection. Fix a nontrivial
additive character \(\psi\). The geometric hypothesis `PhaseUpper` on
an arithmetic complex \(A\) asks that after any finite étale change of
base \(T\to X\), for any map \(z:Y_T\to\mathbb A^2\) over the ground
field, the compact direct image to \(T\) of
\(A|_{Y_T}\otimes z^*\mathcal L_\psi(xy)\) have perverse degrees at
most zero.

`Tested.upperOfPhase` assumes this hypothesis, the affine criterion on
\(X\), and the perverse, mixed and affine test conditions `Tested` on
\(A\). It proves the upper weight bound on the realization of \(A\).
This reduction uses only a special case of `PhaseUpper` in which \(T\)
comes from a finite field extension and the second component of \(z\)
is a constant frequency over that extension.

First `DetectsHeart.finite` passes the criterion to a finite scheme
over the base. Finite pushforward preserves the heart by affine upper
vanishing and the lower bound for integral pushforward. The Weil
criterion on that pushforward reflects the bound by `detectsUpperOfFinitePush`.

For a cartesian square with lower map \(T\to X\) finite étale,
`phaseTest` transfers `Tested` to the pullback with phase by finite
étale descent for twists. `Tested.shriek` on the affine projection
to \(T\) now applies by `PhaseUpper`. The comparison `phaseRealization`
and the composition law for compact direct image give the desired
inequality on \(X\). `phaseFieldTests` constructs this square for
the scalar extension in each field test. The result follows by
`fourierTestsOfFields` and fibrewise Fourier recovery `recoverFourier`.
