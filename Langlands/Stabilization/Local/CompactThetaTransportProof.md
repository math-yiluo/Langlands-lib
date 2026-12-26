# Transport by uniqueness of the expansion

`CompactSystem.compactThetaTransport` proves
`CompactSystem.CompactThetaTransportStatement`, the conjunction of
`TransportStatement` and `SymmetryStatement`. The arguments in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.6, printed pp. 947–948 (PDF pp. 387–388),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, deduce
the independence of $K$, the identities (1)–(2) and the identities (3)–(5)
from the corresponding laws for the ordinary and compact maps, by recurrence
on the definition VIII.1.5(1) or by transport of structure. Here all of them
are reduced to the uniqueness of solutions of that recursion, proved in
`CompactSystem.compactThetaStatement`.

Write $C^G_L$ and $D^H_K$ for the compact maps of the two systems.

## Transport

Let $\theta$ and $\eta$ solve the recursions for $\phi$ and $\psi$. Applying
the linear map $p$ to the recursion for $\theta$ shows that the row
$p\theta$ solves the recursion for the row $p\phi$. By the ordinary change
law and the expansion of $\psi$ in the second system,
$$
p\phi_G(f)=\sum_H\sum_K\eta_K(D^H_K q_{GH}f)
=\sum_K\eta_K\Bigl(\sum_H D^H_K q_{GH}f\Bigr).
$$

* Under `MatrixChange` the inner sum equals $\sum_L t_{LK}(C^G_L f)$.
  Interchanging the sums again gives the expansion of $p\phi$ for the row
  $L\mapsto\sum_K\eta_K t_{LK}$.
* Under `ReindexedChange` the term at $K=eL$ equals
  $\eta_{eL}(t_L(C^G_L f))$. Reindexing the sum by the bijection $e$
  (`Equiv.sum_comp`) gives the expansion of $p\phi$ for the row
  $L\mapsto\eta_{eL}t_L$.

In both cases the expansion implies the recursion, and uniqueness of
solutions identifies the row with $p\theta$.

## Symmetries

The three clauses of `SymmetryStatement` are special cases of the transport
theorem with two systems on the same index set.

* With $p$, $t$ and $e$ the identities, the reindexed case gives $\theta=\eta$.
* Suppose $eG=G$ and the transport of $t_G$ along this equality is
  multiplication by $a\ne0$. The reindexed case gives
  $p\theta_G(x)=\eta_{eG}(t_Gx)$. Moving the index along $eG=G$ (the private
  lemma `move_index`) turns the right side into $\eta_G(ax)=a\,\eta_G(x)$, and
  multiplying by $a^{-1}$ gives the first assertion. If $p=a\,\mathrm{id}$,
  the left side is $a^{-1}a\,\theta_G(x)=\theta_G(x)$, so $\theta_G=\eta_G$.
* For a single operator $d_G$ on each test space, take $q_{GG}=d_G$ and
  $q_{GH}=0$ for $H\ne G$. The two given commuting identities then become
  `OrdinaryChange` and `ReindexedChange` for the system with itself, with
  $e$ the identity, because every sum over $H$ reduces to its term at $H=G$
  (`Finset.sum_eq_single`). The reindexed case gives
  $p\theta_G(x)=\theta_G(t_Gx)$.
