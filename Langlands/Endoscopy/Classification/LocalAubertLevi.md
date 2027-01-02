# Levi data for principal twisted transfer and Aubert duality

The module `Langlands.Endoscopy.Classification.LocalAubertLevi` states, for the principal
twisted transfer to $\mathrm{GL}_N$ of a `PacketTable.Transfers` structure `D`, the inputs
of B. Xu's proof that twisted spectral transfer commutes with Aubert duality, and the
conclusion `Transfers.PrincipalAubert` (module `LocalAubertTransfer`) that follows from
them for the actual cut complex `Y : GLComparison D s H` (module `LocalAubertGL`).

The source is B. Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), 890–960, Appendix A, pp. 946–948.
Xu deduces (A.1) using the Jacquet diagram (A.2), compatibility with parabolic
induction and the signed counting identity (A.3) of Proposition A.1.

## Notation

Xu treats a twisted endoscopic group $H$ of $G$ for $\theta$. Here Xu's $G$ is
$\mathrm{GL}_N(E)$ with its twist, Xu's $H$ is the group of the packet at the key `x`, and
Xu's $\mathcal P^\theta$ is the set of $\theta$-stable standard parabolics of
$\mathrm{GL}_N$. The module writes $G$ for the group of the packet at `x`, as the rest of
the Library does.

A $\theta$-stable standard parabolic $P=MN$ of $\mathrm{GL}_N$ is a cut `t : Cuts N` with
`reflect t = t` (module `TwistedAubert.GLChain`): `t` is the set of positions after which
the block shape breaks, so $M$ has $|t|+1$ blocks and $\theta$ reverses them. The split
component $(A_P)_\theta$ of the twisted Levi $M^\theta$ has dimension
$\lfloor(|t|+1)/2\rfloor$, which is the number of `j ∈ t` with `j ≤ roots N j`; this is the
exponent of the sign in `GLComparison.cuts`.

## Definitions

- `GLComparison.cutTerm Y t` is the summand of `GLComparison.cuts` at the cut `t` without
  its sign: the twisted trace of the cut operator of `Y` at `t`, in the coordinates and with
  the measure of `cuts`. By the definition of `cuts`,
  `Y.cuts f = ∑_{reflect t = t} (-1)^{#{j ∈ t | j ≤ roots j}} Y.cutTerm t f`; for a stable
  cut this is the twisted trace of $\mathrm{Ind}_P\mathrm{Jac}_P$ of the input
  representation, the summand of $\mathrm{inv}^\theta$ in Xu's definition.
- `PrincipalLevis Y` records the Levi data that Xu's argument uses.
  On the side of $G$: a finite type `Std` (the standard parabolics $P'$ of $G$),
  `rank m` ($\dim A_{P'}$), linear maps `indJac m` on finite virtual characters
  ($\mathrm{Ind}_{P'}\circ\mathrm{Jac}_{P'}$, normalized), a type `LeviTest m` of tests on
  the Levi $M'$ of $P'$, the constant term `constant m` of connected tests along $P'$, and
  `jacquet m v`, the character of $\mathrm{Jac}_{P'}v$ on tests of $M'$.
  On the side of $\mathrm{GL}_N$, for each stable cut `t`: a finite type `Weyl t` (Xu's
  $W_H\backslash W_{G^\theta}(H,M)/W_{M^\theta}$), the map `target t : Weyl t → Std`
  ($w\mapsto P'_w$), a type `TwistedTest t` of twisted tests on $M^\theta$, the twisted
  constant term `twistedConstant t` along $P$, the twisted character
  `twistedJacquet t` of $\mathrm{Jac}_P$ of the input, and the relation
  `matching t w` of twisted tests on $M^\theta$ with tests on $M'_w$ for the endoscopic
  datum $(M'_w,\xi_{M'_w})$ of $M$.
  The structure records data only; the following predicates state the properties that
  Xu's argument uses.

## Inputs

For `L : PrincipalLevis Y`:

- `L.TwistedInduction`: van Dijk's formula for the cut terms,
  `Y.cutTerm t f = L.twistedJacquet t (L.twistedConstant t f)`: the twisted trace of
  $\mathrm{Ind}_P\sigma$ at $f$ is the twisted character of $\sigma$ at the twisted constant
  term of $f$.
- `L.Induction`: van Dijk's formula on $G$: on connected tests,
  $\Theta_{\mathrm{Ind}_{P'}\mathrm{Jac}_{P'}v}(h)=\Theta_{\mathrm{Jac}_{P'}v}(h_{P'})$.
- `L.Descent`: if the twisted test $f$ and the connected test $h$ match for the principal
  transfer, then for every `w` the twisted constant term $f_P$ and the constant term
  $h_{P'_w}$ match for $(M'_w,\xi_{M'_w})$. Together with the two formulas of van Dijk this
  is the compatibility of transfer with parabolic induction,
  $\mathrm{Ind}^G_P\,\mathrm{Tran}^{M^\theta}_{M'_w}=\mathrm{Tran}^{G^\theta}_H\,\mathrm{Ind}^H_{P'_w}$
  in Xu's notation.
- `L.Jacquet` expresses the identity following Xu's diagram (A.2) on p. 947,
  $\sum_w\mathrm{Tran}^{M^\theta}_{M'_w}\mathrm{Jac}_{P'_w}\Theta^H
  =\mathrm{Jac}_P\,\mathrm{Tran}^{G^\theta}_H\Theta^H$: if the input character
  `Y.transport.inputTrace` agrees with the character of $v$ on all matching pairs, then
  for every twisted test $\varphi$ on $M^\theta$ and every family $(\psi_w)$ of tests with
  $\psi_w$ matching $\varphi$ for $(M'_w,\xi_{M'_w})$,
  `L.twistedJacquet t φ = ∑ w, L.jacquet (L.target t w) v (ψ w)`.
- `L.Signs` expresses Xu's Proposition A.1, (A.3) on p. 948. For every `m`,
  $\sum_{P}(-1)^{\dim(A_P)_\theta}\,\#\{w:P'_w=P'\}=(-1)^{\dim A_{P'}}$, the sum running
  over the stable cuts.
- `L.Dual J`: the duality `J` is Xu's normalization of the Aubert involution,
  $\mathrm{inv}_G=\sum_{P'}(-1)^{\dim A_{P'}}\mathrm{Ind}_{P'}\mathrm{Jac}_{P'}$: on
  connected tests, `J.realize (B.P x) 0 v` is
  $\sum_{P'}(-1)^{\dim A_{P'}}\Theta_{\mathrm{Ind}_{P'}\mathrm{Jac}_{P'}v}$.

None of these inputs assumes that transfer commutes with Aubert duality.

## The statement

`PrincipalXuStatement` says: for every `D`, key `x`, swap `s`, cut complex
`Y : GLComparison D s H`, duality `J` and Levi data `L : PrincipalLevis Y` satisfying
`TwistedInduction`, `Induction`, `Descent`, `Jacquet`, `Signs` and `Dual J`,

`D.PrincipalAubert x J Y.transport.inputTrace Y.cuts`,

that is, whenever the input character is the transfer of a finite virtual character $v$,
the signed sum of the cut terms is the transfer of the Aubert dual of $v$. This is Xu's
diagram (A.1) for the principal twisted endoscopic datum, in the form in which
`AubertFamily.principal_of_aubert` uses it with `J := U.J`. The module states this and
does not prove it; it proves none of the inputs.
