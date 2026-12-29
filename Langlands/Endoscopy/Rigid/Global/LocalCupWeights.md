# Pairing arrays of local units with global characters

This finite-product calculation adapts `IdentityPairing` and
`TransitionPairing` to the localization in Kaletha, *Global rigid inner
forms* (2018), §3.3. Fix the finite quotient $Q$, exponent $n$, set $S$
and a place $v$. Let $p$ be the map from the absolute Galois group of
$F_v$ to $Q$. For a table $X$ of units in $\overline{F_v}$ and a
character $\varphi\in M_i$, define
$$
 W_\varphi(X)=\prod_{q\in Q}\prod_{u\in S}
      X(q,u)^{m(\varphi(u,q))},
 \qquad m(t)/n=t\quad\text{in }\mathbf Q/\mathbf Z.
$$
`weight` uses the same chosen numerators as `evalU`. It is multiplicative
in $X$. When $X$ takes values in $\mu_n$, only the residues of the
exponents matter, so it is also a character in $\varphi$. The resulting
point is transported to the global closure by the inverse of `extendEquiv`.
Changing variables by left multiplication by $p(\sigma)$ shows that
$X(q,u)\mapsto\sigma X(p(\sigma)^{-1}q,u)$ induces the decomposition
action on this point.

Two consequences of the defining sums in `M` will be used for tables
with values in $\mu_n$.

* `weight_column` gives weight one for an entry depending only on $q$,
  since $\sum_u\varphi(u,q)=0$.
* `weight_cosets` gives weight one if, at each $u$, the entries are
  constant on every $qj_u(D_u)$, where $j_u$ includes the finite local
  quotient in $Q$. Partition the product by these cosets. Injectivity of
  $j_u$ identifies each fibre with $D_u$, and the sum of the character
  along the fibre is zero.

For a local representative $f$, `spread` puts $f(d)$ at $(j_v(d),v)$
and one elsewhere. If $v\in S$, reindex the surviving factors by $D_v$.
The resulting weight is exactly `evalU` of `localize` on the class of
$f$. If $v\notin S$, all entries are one and the localized character
is zero. This proves `weight_spread` in both cases.
