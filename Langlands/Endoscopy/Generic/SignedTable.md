# The signed chart for principal calibration and twisted matching

`SignedTableStatement` specializes the common nilpotent family to the
positive-degree general linear lift at a packet table entry. Use the matrix,
field, topology and representation hypotheses of `SignedCalibrationStatement`.
In particular $E/F$ is a finite normed extension with $E$ a `PadicField`,
$F$ a characteristic-zero ultrametric local field with proper norm and
$\sigma$ an involutive $F$-automorphism of $E$. Both fields are in `Type`.
Fix a connected packet with Whittaker datum, table chart and a label-preserving
bijection on full packet occurrences. The isomorphism from
$G=\mathrm{GL}_{n+1}(E)$ to the table group respects regular Haar measure
and the signed twist $\theta$. The admissible irreducible representation is
identified with the transported table model. A nonzero Whittaker functional
for the trace pullback of the unitary additive character is fixed by the
transported extension.

Let $H$ be the full fixed group and $T$ the space of signed skew matrices.
For each additive Haar measure on $T$ we obtain continuous conjugation
commuting with scalars, the opposite shift $z$, two-sided Haar measure on
$H$, a clopen invariant identity neighborhood $V$ and an exponential chart
$e$ taking zero to one with target in $V$. The symmetric nondegenerate
pairing is the signed trace form. The twisted push $P$ has the fiber formula
with denominator $\delta$, and $u$ has integral one. Here $\delta$ and
$\tau$ are the powers of the modulus of multiplication by two specified in
`SignedTestsStatement`, and $d=\sqrt{\tau}/\sqrt{\delta}>0$.

There are a germ $\Gamma$ with a finite regular family, distinguished index
$r_0$ at $z$, invariant coordinates $\xi$ with fiber through zero the entire
nilpotent cone, and nonzero scalars $t_l$ tending to zero. Write $D$ for
$\Gamma.\mathrm{dim}$ and $k$ for the dimension of the kernel of the
commutator with $z$ on $T$. Then $\dim_F T=D+k$. The lift at $l$ applies
`regularDilation` of dimension $D$ with $t_l$, followed by `tensorLift`
using $e,P,u$.

* One open neighborhood $\Omega$ of zero in the chart source works for
  every normalized transfer datum forming a class system for $N$ whose
  representative norms $y\theta(y)$ are separable over $E$. Fix $s\ne0$.
  For each $l,\gamma$ the measured row $R_{l,\gamma}$ indexes precisely
  the representatives meeting $e(\Omega)$ up to twisted conjugacy. Its term
  at $x$ corresponds to a representative $y$ conjugate in this sense to
  $e(t_l^2x)$ with $t_l^2x\in\Omega$. Its weight is the transfer factor
  at $(\gamma,y)$ divided by $\delta s|t_l|_F^D$, using the Haar modulus.
  For $t_l^2v\in\Omega$, $N(\gamma,e(t_l^2v))$ holds exactly when $v$
  lies in a unique term orbit. For each Lie test $\varphi$, eventually the
  twisted matching sum on its lift equals
  $s|t_l|_F^{-2k}R_{l,\gamma}(\varphi)$ for every $\gamma$.
* Multiply each regular distribution by an arbitrary positive factor, with
  factor one at $r_0$. The result still satisfies `SignedGermData` and
  `InvariantFiber` for the same coordinates, and the regular Fourier
  distributions are independent. For this choice, take an ordinary germ
  model with `OrbitFiber`, `Orbital`, scaled charts for the same $t_l$ and
  outer compatibility in the even orthogonal case. Assume adjoint tests
  and transfer on the projected principal matching relation with the
  indicated $d,c,\Delta$, using the lift above and these rescaled Fourier
  distributions. Whittaker lattices at the chosen ordinary orbit then give
  `PrincipalCalibration`.

The derivation uses `SignedFamilyStatement` on the actual fixed group and
`SignedNormRowsStatement` on its chart. Rank-nullity gives the correction
exponent. `PrincipalRealizationStatement` identifies the twisted trace
needed by `PrincipalCalibration.gl`. The weighted twisted sum alone does
not establish the projected transfer or the ordinary hypotheses.
