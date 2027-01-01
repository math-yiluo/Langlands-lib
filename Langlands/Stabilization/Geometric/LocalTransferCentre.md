# The auxiliary central character from relative transfer factors

Arthur, *A stable trace formula III. Proof of the main theorems*, p. 8
and §3, pp. 28–30, uses the character of the inverse image of the
prescribed centre on the auxiliary extension. This module constructs
local data of the form `AuxiliaryHeight.FullCentre` for the character
condition in (3.2′). The construction uses the translation formula in
`Endoscopy.GeometricTransfer.CentralCompatibility`.

## Inputs and character

Fix the source centre and its smooth unitary character $\zeta$. For a
local weighted datum, `TransferCentre` specifies a subgroup of the
endoscopic group's rational points whose entire inverse image $D$ in
the auxiliary group is central. A continuous homomorphism $\pi$ from
$D$ to the source centre kills the auxiliary kernel. For every $z\in D$
the simultaneous translation $t_z$ by $z$ on the auxiliary side and
$\pi(z)$ on the source side must satisfy `CentralTranslation.Compatible`.
This requires preservation of the strong rows, identification of the
matching loci, and invariance of the relative factor on translating
both arguments. Finally, one matched pair $x_0$ is given, with
$|\Delta(t_z x_0)|=|\Delta(x_0)|$ for every $z$.

The factor ratio
$$
  b(z)=\Delta(t_z x)/\Delta(x)
$$
is independent of the matched pair $x$ by `Compatible.scalar_eq`.
The modulus hypothesis at $x_0$ therefore makes $b$ unitary.
`ratio` uses `Compatible.scalar_mul` and multiplicativity of $\pi$
to make it a circle-valued character. `ratio_kernel` identifies its
value on the image of $c$ from the kernel as $\chi(c)^{-1}$, by
`kernel_scalar` applied to $x_0$. Hence `full` gives a character
$$
  \widetilde\zeta'(z)=\zeta(\pi(z))\, b(z)^{-1}
$$
whose inverse restricts to $\chi^{-1}$. The construction is conditional
on the stated local matching data and modulus comparison.

## Compact transfer and smoothness

Write $T$ for compact transfer, $u$ for source translation and $v$
for auxiliary translation. The density of the strong rows and local
constancy of stable orbital integrals give `Determines` for the
matching rows. With the measures from `SourceCentre`,
`Compatible.transfer` now gives
$$
  v_z(Tx)=b(z)\,T(u_{\pi(z)}x)
$$
on the stable orbital quotient. Evaluation on the common regular
rows and `ratio_eq` give `matchesCentre`, the hypothesis of
`SupplementaryDatum.theta_mem_of_transfer` concerning compact transfer.
This argument permits independent choices of the representatives in
the two matching rows.

If $T$ is nonzero, choose $x$ with $Tx\ne 0$. A Schwartz–Bruhat
representative of $x$ and an auxiliary representative of $Tx$ each
have a compact open subgroup of bi-invariance. For the latter this
uses `auxiliary_uniform`, allowing support compact modulo the kernel.
Continuity of $\pi$ gives a neighbourhood of the identity in $D$
where both classes are fixed. Cancelling $Tx$ proves `ratio_one`.
By multiplicativity $b$ is then locally constant everywhere, so
`smooth` follows from smoothness of $\zeta$. Alternatively,
`smooth_of_factor` only requires $\Delta(t_z x)=\Delta(x)$ near the
identity for one matched pair, even if $T=0$.
