# Harish-Chandra's bound on one Cartan

`orbitalBound` proves [Harish-Chandra's bound](OrbitalBound.md) by applying
[`orbitalBoundReduction`](OrbitalBoundReductionProof.md) to
[`CartanProper.cartanProperness`](CartanProper.md) and
[`orbitalLocalBound`](OrbitalLocalBoundProof.md).

Fix a Schwartz–Bruhat test $f$ and a regular point $X$. Every regular $Y$
with the same rational centralizer as $X$ lies in the Cartan subalgebra of $X$.
If $J_G(Y,f)$ is nonzero, some conjugate of $Y$ lies in the support of $f$,
since otherwise the integrand on the quotient vanishes identically.
Cartan properness therefore places all such $Y$ in a single compact subset
of the Cartan.

At every point of this compact set, including singular points, the local
estimate bounds $|J_G(Y,f)|$ on the specified regular points in a
neighbourhood. Compactness gives a common bound $c$ from finitely many
neighbourhoods. Taking $\max(1,c)$ gives a strictly positive bound that
also covers the points where the integral vanishes. The argument uses
`Kernel.J` with the given coherent measures throughout.
