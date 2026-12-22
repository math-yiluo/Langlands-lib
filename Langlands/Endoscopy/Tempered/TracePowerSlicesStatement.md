# Regular slices with weighted trace invariants

`Langlands.Endoscopy.Tempered.TracePowerSlicesStatement` derives a criterion
for the regular orbital comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It uses only one fiber of the trace invariants.

Use the characteristic-zero local field, group, Haar measures, space $Y$,
algebra $R$, embedding $i$, faithful conjugation action via $\rho$ and
exponential chart $e$ of `AdjointSlicesStatement`, with $B=F^n$ and
Borel additive Haar measure $db$. Let $t:R\to F$ be linear and cyclic,
with $t(i(y)i(z))$ nondegenerate on $Y$. For $j\in\mathrm{Fin}(n)$ fix
$k_j\in\mathbb N$ and $u_j\in R$ commuting with $i(Y)$ and $\rho(G)$. Set
$$
v_j(w)=u_j i(w)^{k_j},\qquad \chi_j(w)=t(u_j i(w)^{k_j+1}).
$$
Suppose all $v_j(w)$ belong to $i(Y)$. Define $C_w$ by
$i(C_w(z))=\sum_j z_j v_j(w)$.

Let $x_r$ denote the points of orbital terms $N_r$ giving the regular
distributions of the character germ $D$, and $X_l$ those of a nonempty
finite row $A$. In each list distinct indices give distinct orbits.
Assume the following.

* At each $x_r$, the commutator with $i(x_r)$ preserves $i(Y)$ and
  the $v_j(x_r)$ form a basis of the centralizer of $i(x_r)$ in $i(Y)$.
* For $s\in F^\times$ with $\lVert s\rVert<1$, each $x_r$ equals
  $s^2(g_r\cdot x_r)$ for some $g_r\in G$. The exponent $D.\mathrm{dim}$
  equals $\sum_j 2k_j$. The orbits of the $X_l$ exhaust exactly one
  fiber $\chi^{-1}(b)$.
* At $x_r$ and $X_l$ the `FrameMass` conditions in the coordinates
  $e\circ C_w$ hold with densities $c_r\ne0$ and $a_l$ relative to $db$.
  Whenever $x_r$ is in the closure of the set of $s^{2m}(g^{-1}\cdot X_l)$
  for $m\in\mathbb N$ and $g\in G$, term $l$ has weight $\Delta_r(a_l/c_r)$.

Then $\chi$ is continuous and invariant and `A.RegularSlices D s Δ` holds.
This gives the isolating patches and the eventual quotient volume identities
of `RegularSlices`, conditional on the stated fiber, density and weight data.
