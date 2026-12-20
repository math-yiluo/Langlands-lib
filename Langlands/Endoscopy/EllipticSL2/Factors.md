# The elliptic factor in trace coordinates

`Langlands.Endoscopy.EllipticSL2.factor` uses the final formula of
T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
Example 3.37, pp. 74–75, with the relative sign of (3.5.1), pp. 69–70.
The comparison is with (2.5.1), p. 59 (`singapore-endoscopy-beyond-2024`,
PDF pp. 87–88, 82–83 and 72, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $E=F(\eta)$ with $\eta^2=d$ nonsquare. For $z=a+b\eta$ of norm one and
$\delta\in\mathrm{SL}_2(F)$, `Matches` means $b\ne0$ and
$\operatorname{tr}\delta=2a$. These are the coordinates of the regular
trace fibre in [Conjugacy](Conjugacy.md). Inversion of $z$ preserves this
condition since $z^{-1}=\bar z$. The norm equation gives
$\operatorname{tr}(\delta)^2-4=4db^2$ there.

The input $v$ is a real-valued absolute value of $F$. For the local formula
use the normalized one, in particular the usual absolute value on the real
line. The complex parameter $L$ is for $\lambda(E/F,\psi)$ and is left
free. With $\kappa$ the norm sign extended by zero (`normWeight`), write
$$
 D_v(\delta)=\sqrt{v(\operatorname{tr}(\delta)^2-4)},\qquad
 B(z)=L\,\kappa(b)D_v(M_d(z)).
$$
These are `rootFactor` and `baseFactor`. In the nonarchimedean normalization
`rootFactor` specializes by definition to [deltaIV](Discriminant.md).
The factor is zero off the matching locus and on it is
$$
 \Delta(z,\delta)=B(z)\operatorname{classSign}(z,\delta).
$$
At $M_d(z)$ for $b\ne0$ this is $B(z)$. The convention keeps the positive
discriminant in the factor for use with raw orbital integrals.

The following deductions use [LocalClasses](Local.md) as a hypothesis.
Its norm quotient isomorphism makes $\kappa$ multiplicative. Since every
nonzero argument gives a sign, $\kappa(x/y)=\kappa(x)\kappa(y)$, also
with the zero extension. Thus the normalization `lectureFactor` in (2.5.1)
is $\kappa(2)B(z)$ because its denominator is $\eta$ in place of $2\eta$.
For the scaled representative of determinant label $u$, `factor_scaled`
gives $B(z)\kappa(u)$. Cancelling the two occurrences of $\kappa(b)$ gives
`factor_eq_entry` on matching pairs,
$$
 \Delta(z,\delta)=L\,\kappa(\delta_{12})D_v(\delta).
$$
In particular `factor_inv` gives invariance under $z\mapsto z^{-1}$.
In characteristic zero, for $L\ne0$, `factor_ne_zero_iff` identifies the
support in the pointwise sense with `Matches`, using nonvanishing of the
upper right entry and $4db^2$. Under `LocalStatement`, `real_factor`
replaces $\kappa(\delta_{12})$ by the ordinary sign. The comparison with
the cohomological character is formulated in [Kappa](Kappa.md). These
coordinate identities leave the construction of the local constant and
the comparison with the individual Langlands–Shelstad terms separate.
