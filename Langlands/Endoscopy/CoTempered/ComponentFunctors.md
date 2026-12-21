# Normalized Jacquet restriction and induction on an open component

`ComponentFunctors` gives the comparisons for the two choices of parabolic in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.2 p. 17 and Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
These are derived comparisons for smooth complex representations. They do
not require irreducibility or finite length.

Let $G$ be a locally compact nonarchimedean group, $H$ an open subgroup,
$P=MN$ a semidirect decomposition with closed $N\le H$. `ClassicalLevi.par`
forgets the product coordinates to give such a parabolic datum, with the
containment in $H$ supplied separately. `Component.part` uses the intersections
with $H$, as subgroups of $H$. Write $P_0=P\cap H$ and $M_0=M\cap H$.
`res` restricts the action from $M$ to $M_0$.

* `modulus` applies the Haar conjugacy comparison
  `closedNormalizerCharacter_subgroupOf_of_mem` to $N$ and its copy in $H$.
  It gives equality of conjugation moduli on $M_0$ even when $M$ meets both
  components. `inverseHalf` takes the inverse of the positive square root.
* `jacquet` identifies $r_{P_0}(\pi|_H)$ with $r_P(\pi)|_{M_0}$.
  `Localization.transportEquiv` uses the bijection of radicals and the
  identity on the carrier. The action on a class is the class of the action
  multiplied by the inverse half-modulus, so `inverseHalf` gives equivariance.
  `jacquet_mk` states the formula on representatives.

For induction assume also `Reflection H ε`, so $G$ has two cosets with
representatives $1,\epsilon$ and $\epsilon^2=1$.

* If $P$ meets both cosets, `covered` applies `Component.restrictEquiv`
  with the identity on the inducing carrier. Restriction of functions to
  $H$ identifies $i_P(\sigma)|_H$ with $i_{P_0}(\sigma|_{M_0})$.
* If $P\le H$, `inducing` identifies the two coefficient actions on $P_0$
  using `part_projection` and `part_half`. Thus `Reflection.stage_pieces`
  gives `contained`. Extension by zero embeds the connected induction and
  the sum of this embedding and its $\epsilon$-translate is bijective on
  two copies of its carrier. The second copy carries the conjugate action.

For the even orthogonal group the first formula for induction applies to
a stable flag and the second to an essential, exchanged wing. Maximality
of $P_0$ plays no role in any of the comparisons.
