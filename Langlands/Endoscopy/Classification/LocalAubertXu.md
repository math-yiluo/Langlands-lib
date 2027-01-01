# Regrouping the terms in Xu's diagram (A.1)

`Transfers.principalAubert_of_expansion` in `LocalAubertXu` proves the finite sum
identity needed for principal twisted transfer to commute with Aubert duality.
It gives `D.PrincipalAubert x J Θ T` as defined in `LocalAubertTransfer`.
The expansions of the distributions and the sign identity are hypotheses.

The argument comes from B. Xu, *On Mœglin's parametrization of Arthur packets for
p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), Appendix A,
pp. 946–948 (`xu-2017-moeglin-parametrization-pdf`, SHA-256
`ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
In Xu's notation the transfer goes from $H$, here the group of the packet at `x`,
to the twisted group $G^\theta$. The sum for $\mathrm{inv}^\theta$ on p. 946 runs
over the stable standard parabolics $P$ of $G$. For each $P=MN$, a double coset
$w\in W_H\backslash W_{G^\theta}(H,M)/W_{M^\theta}$ determines a standard
parabolic $P'_w$ of $H$.

## Expansions on matching tests

Fix a finite virtual character `v` whose realization agrees with `Θ` on every
matching pair for `(D.L x).principal`. Fix one such pair `(f,t)` and write
$C_m$ for `B.S.realize _ (IJ m v) t.val`. Here `m : Λ` indexes the standard
parabolics $P'$ of $H$ and `IJ m` represents normalized induction after the
normalized Jacquet functor along $P'$.

* `hT` writes `T f` as the signed sum of `term p f` over `p ∈ s`, with `p`
  indexing $P$ and `ε p` representing $(-1)^{\dim(A_P)_\theta}$.
* `hterm` gives `term p f` as $\sum_{w\in\Omega_p} C_{\mathrm{lev}(p,w)}$.
  The finite type `Ω p` models the double cosets for `p`, and `lev p` sends
  $w$ to the index of $P'_w$. This is the expansion obtained at the foot of
  p. 947 from diagram (A.2) and compatibility with parabolic induction.
* `hJ` gives `J.realize (B.P x) 0 v t.val` as $\sum_m\varepsilon'_m C_m$,
  the definition of $\mathrm{inv}^H$ on p. 948.

## Counting each coefficient

The proof rewrites both sides by `hT` and `hJ`. For each `p`, the local equality
`hfib` uses `Finset.sum_fiberwise` with `lev p`. On the fibre over `m`, each
summand equals $C_m$ by membership in the filter defining the fibre.
`Finset.sum_const` and `nsmul_eq_mul` therefore give $n_{pm}C_m$, where
$n_{pm}=\#\{w\in\Omega_p:\mathrm{lev}(p,w)=m\}$.

Substituting `hterm` and `hfib` into the first sum gives

$$
\sum_{p\in s}\varepsilon_p\sum_m n_{pm}C_m
=\sum_m\Bigl(\sum_{p\in s}\varepsilon_p n_{pm}\Bigr)C_m
=\sum_m\varepsilon'_m C_m.
$$

The second equality is `hsign`, Xu's Proposition A.1, equation (A.3) on p. 948.
Lean uses it from right to left, distributes products over sums, exchanges the
sums with `Finset.sum_comm`, and identifies corresponding terms by associativity.
This proves the required equality on each matching pair, as in (A.1).
