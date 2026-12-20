# Determination of the paired extension by product tests

`PacketTable.Transfers.Operators.LeviSignedTraceStatement` gives a
conditional form of the extension step in [AGIKMS, §1.10 and §§6.2–6.3](https://arxiv.org/abs/2410.13504v3).
It combines the [signed Levi comparison](LeviSignedAction.md) with the
product-test method of Lemma 6.3.1. Twisted transfer for general signed
permutations is an explicit input. The single-block argument alone does
not establish that transfer.

## Fixed coordinates and measures

Fix `R : D.Operators`, `p : B.Presentation x` and `U : R.linear.Twists p`.
Write $H$ for the GL product, $G_0$ for the full residual group, $\rho$ for
the GL product representation, and $\pi_c=\rho\boxtimes\pi_{0,c}$ for
`R.linear.inducing p c`. Require the fixed lifts to act by `U.conjugate`
and each occurring group twist $\theta_b$ to be involutive. `LeviFactors`
requires second countability of each occurring GL group and of $G_0$.
`glGroup` uses the product of the specified GL Haar measures and the full
GL product as identity component. On $H\times G_0$ the measure is the
product of this measure and the given residual Haar measure. No change of
scale is implicit. All tests are Schwartz–Bruhat functions.

## Product identity

Take $w$ in the signed permutation group and a full residual representative
$s$. Denote its class modulo the full central relations by $a=[s]$. For
some $\epsilon=1$ or an outer involution in the even orthogonal case, set

$$
 E'_{w,s,c}=\pi_c(1,\epsilon)\,E_{w,a,c},
 \qquad E_{w,a,c}=\texttt{R.extension}\ p\ w\ a\ c.
$$

For an operator $A$ let $\Theta_{\pi,A}$ denote `twistedDistribution`
with the measures above. Write $c_j$ for the class of occurrence $j$,
$\chi_j$ for its pairing, $s_\psi$ for the residual Arthur element, $d$
for the kind index, and $A_w$ for `U.signed w`. Then `trace` evaluates

$$
 d^{-1}\sum_j \chi_j([s_\psi])\,
 \Theta_{\pi_{c_j}, E'_{w,s,c_j}}
   (f\otimes L_{\epsilon^{-1}} h).
$$

`ProductIdentity` requires the following data for every $w,s$.

* In the even orthogonal case `DetCompatible` requires component splitting
  of tests, component $\det(s)$ for $\epsilon$, and a determinant action
  on the packet. It supplies residual equivalences twisting the action by
  the determinant sign and commuting, after tensoring with the identity,
  with the shifted extensions for determinant partners.
* For each $h$ satisfying `B.S.Support` at $s$, there are finitely many
  pairs of tests $k_j$ for `D.E p.residual s` whose tensor sum matches $h$
  (`ECR.Parabolic.MatchesSum`). For every $f$ on $H$, the preceding
  weighted expression equals
  $\Theta_{\rho,A_w}(f)\sum_j (D.E\ p.\mathrm{residual}\ s).\mathrm{value}(k_j)$.
  This is the required §1.10 identity after evaluation of the GL factor.
  It is a condition on traces summed over the packet.
* For a sum of size other than one, including zero, require the corresponding
  `ECR.Parabolic.TensorRelation`. For a singleton the statement uses the
  separately assumed `D.ECR2 p.residual`.

## Result and scope

Fix an occurrence $k$ of $c$ and suppose that every occurrence of $c$ has
its character. The conclusion identifies $E_{w,a,c}$ for every $w,a$ with
$\chi_k(a)(A_w\otimes 1)$ and gives `ChangeCancels`, `ResidualFormula` and
`ExtensionMultiplicative`. Thus the character is used exactly once.
The theorem keeps the full quotient and all occurrences even for disconnected
groups. It makes no assertion for a fibre carrying different characters.
The GL and residual transfer inputs, determinant compatibility, and
normalization of the single-factor twists must be justified for the local
data under study. The argument places no regularity hypothesis on a family
of unpaired operators and does not prove such regularity.
