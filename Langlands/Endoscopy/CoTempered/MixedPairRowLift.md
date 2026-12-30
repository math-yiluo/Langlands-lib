# Arthur's actions on row quotients and the Whittaker normalization of the Levi

This module joins [`MixedPairStandard`](MixedPairStandard.md) and
[`MixedPairLeviRows`](MixedPairLeviRows.md). Suppose the blocks $J_0$ of a Levi subgroup
carry Arthur's normalized actions and are Langlands quotients of strict tempered row
standard modules. Then the conjugated actions on any isomorphic realization $J$ of the
row quotients give the Whittaker normalization of the twisted Levi identification
required by [`TwistedGL.NormalizedArthurStatement`](../TwistedGL/NormalizedArthurStatement.md).

## Results

- `exists_rowLift`: let `r : ArthurNormalized σ hσ ψ W act` with $W$ of rank $n>0$. Let
  $W$ be an irreducible quotient of the row standard module
  $Y = \delta_1\nu^{v_1}\times\cdots\times\delta_k\nu^{v_k}$ (`twistedProductInduced`)
  with irreducible tempered $\delta_j$ and strictly decreasing real $v$. Let
  $q: Y\to J$ and $\varphi: J\cong W$. Then there is a $\theta$-twisted automorphism $a$
  of $Y$ which fixes a nonzero Whittaker functional and satisfies
  $\varphi(q(a x)) = \mathrm{act}(\varphi(q x))$. The row data form a tempered Langlands
  datum with standard module $Y$ and Langlands quotient $W$. So
  `nonempty_equiv_standardModule` gives an isomorphism of the model of `r` with $Y$, and
  `exists_lift` gives $a$.
- `exists_isNormalizedLeviQuotient`: let $q$ be row maps onto blocks $J$ of a shape $D$
  with positive block sizes. Let $w$ undo the reversal of the blocks. Suppose the rows
  are irreducible tempered with strictly decreasing real exponents, and every $J_{0,i}$
  is an irreducible quotient of its row standard module. Let $\varphi_i: J_i\cong J_{0,i}$
  and let `act i` carry Arthur's normalizations `r i`. Then there are $\theta$-twisted
  automorphisms $\beta_i$ of $J_i$ with $\varphi_i\circ\beta_i = \mathrm{act}_i\circ\varphi_i$
  such that `TwistedGL.IsNormalizedLeviQuotient` holds for $q$, $w$ and the block
  equivalences `twistEquiv (J i) (β i)`.

## Proof of the normalization

Set $\beta_i = \varphi_i^{-1}\circ\mathrm{act}_i\circ\varphi_i$. It is $\theta$-twisted
because $\varphi_i$ intertwines and `act i` is $\theta$-twisted. For each row,
`exists_rowLift` gives $a_i$ fixing a nonzero Whittaker functional $\Omega_i$ with
$\varphi_i(q_i(a_i x)) = \mathrm{act}_i(\varphi_i(q_i x))$, that is,
$q_i\circ a_i = \beta_i\circ q_i$. Then `isNormalizedLeviQuotient_of_rows` applies.
