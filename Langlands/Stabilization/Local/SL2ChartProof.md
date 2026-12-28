# Testing the spherical line and separating regular point masses

`SL2Check.chart` proves `ChartStatement` from `ShellStatement`. The norm of
two in $\mathbb Q_3$ is one, so injectivity of the integer powers of three
gives degree zero. The support formula for the off-diagonal slice makes its
unweighted integrand one throughout the integral ball. The normalized Haar
integral is one. Thus evaluation at $u=2$ sends `source.classOf c` to
$1\cdot c=c$, proving injectivity of `source.classOf`. Multiplying the
Schwartz–Bruhat representative of the characteristic function of $K$ by
$c$ gives an actual compact test on $\mathrm{SL}_2(\mathbb Q_3)$ for
each scalar.

For a finite relation among regular masses, fix an index and remove the
other finitely many points from the torus. The resulting open neighborhood
contains a compact clopen neighborhood of the chosen point. Its characteristic
function defines a compact test. Pairing with its class extracts the chosen
coefficient, which must therefore be zero.

The map taking finitely supported coefficients to linear combinations of
regular masses is consequently injective. Its algebraic left inverse sends
an individual mass to the corresponding coordinate vector. Evaluating the
linear combination of the prescribed values $v$ on that vector gives
$v(u)$. Multiplying by the recovered scalar proves
`fromValues v (delta u) (source.classOf c)` $=c\,v(u)$.
The extension is algebraic, so this formula imposes no continuity
condition on $v$.
