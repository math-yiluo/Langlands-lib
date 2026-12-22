# The quadratic λ-factor from Tate's epsilon value

Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
p. 59, equation (2.5.1) and the discussion following it (PDF p. 72),
uses the central epsilon factor for the quadratic character of the field
extension. Here the extension is $E=F(\sqrt d)$ for nonsquare $d$.

`normCharacter d` is the continuous complex quasicharacter $\kappa$ of
$F^\times$ with kernel the norm group and values in $\{1,-1\}$. For
nonarchimedean local fields of characteristic zero its existence and
uniqueness follow from `SU21.existsUnique_isNormSign` and the dimension
of the quadratic algebra. `normCharacter_apply` identifies its value on
every unit with `normWeight d` by testing membership in the norm group.

For a p-adic field equipped with `TopologicalData`, `tateLambda` uses
`SU21.quadraticLambda` to set
$$
  \lambda(\psi,dx)=\epsilon(1/2,\kappa,\psi,dx).
$$
For $dx$ self-dual with respect to $\psi$, `tateLambda_spec` gives
nonvanishing, $\lambda^2=\kappa(-1)$ and
$\lambda(\psi_{-1},dx)=\kappa(-1)\lambda(\psi,dx)$ from
`SU21.quadraticLambda_spec`. More generally, for $a\in F^\times$ put
$\psi_a(x)=\psi(ax)$. `tateLambda_scale` proves
$$
  \lambda(\psi_a,|a|^{1/2}dx)=\kappa(a)\lambda(\psi,dx)
$$
for arbitrary additive Haar measure. It specializes
`TateRecovery.epsilon_scale` at the central point, where the remaining
power of the normalized absolute value has exponent zero.
