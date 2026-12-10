# Compact root reflections on the kernel of a root character

Let \(H\) be the Cartan subgroup of a θ-stable Cartan subalgebra and let
\(\xi_\alpha\) denote its character on the root line for \(\alpha\). If a
root vector has the form \(X+iY\), then a point \(c\in H\) with
\(\xi_\alpha(c)=1\) fixes \(X+iY\). Taking the real coefficient gives
\(\operatorname{Ad}(c)X=X\). Equivariance of the exponential under
conjugation then shows that \(c\) commutes with the reflection
exponential constructed from \(X\).

On an elliptic Cartan, the phase construction in
`EllipticCartanRootCharacter` supplies a vector \(Y_0\) on the coroot
line with \(\xi_\alpha(\exp Y_0)=\xi_\alpha(b)\) for any \(b\in H\).
The pullback defining the \(\rho\)-cover lifts this factorization. For a
lift \(x\) of \(b\), `rhoCoverRootPhaseRemainder` is the point
\(\widetilde{\exp}(Y_0)^{-1}x\) projects to \(\exp(-Y_0)b\) in
\(\ker\xi_\alpha\). Thus the split into a coroot exponential and a
point over the kernel applies to every point of the cover.

The two results follow from the scalar-action calculation in
`EllipticCartanRootCharacter`, the conjugation formula in
`ProductExpChart`, and the lift from `CartanRootCharacterExponential`.
