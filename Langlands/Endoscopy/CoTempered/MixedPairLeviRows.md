# Whittaker normalization of the twisted Levi identification of row quotients

This module specializes [`MixedPairLevi`](MixedPairLevi.md) to blocks $J$ and the blocks
$J\circ\theta$ of `twistedBlocks`, over the $p$-adic field $E$ with the pinned twist
$\theta$ given by $\sigma$. The permutation $w$ of the blocks undoes their reversal:
$\operatorname{rev}(w^{-1}i) = i$.

## Results

- `leviIdentification_twisted_tprod`: with the match of `thetaBlocks_permuted_heq`
  ([`MixedPairTransport`](MixedPairTransport.md)), the twisted Levi identification sends
  $\bigotimes_i y_i$ to $\bigotimes_i e_i(y_i)$. This is `leviIdentification_tprod` with
  $x = y$, since $\operatorname{rev}(w^{-1}i) = i$.
- `isNormalizedLeviQuotient_of_rows`: let $q_i$ map the row standard modules
  $Y_i$ (`refinedBlocks`) to the row quotients $J_i$. Let $a_i$ be $\theta$-twisted
  automorphisms of $Y_i$ fixing nonzero Whittaker functionals $\Omega_i$, and let
  $\beta_i$ be $\theta$-twisted automorphisms of $J_i$ with $q_i\circ a_i = \beta_i\circ q_i$.
  Then `TwistedGL.IsNormalizedLeviQuotient` holds for $q$, $w$ and the block equivalences
  `twistEquiv (J i) (β i)` of [`MixedPairTwisted`](MixedPairTwisted.md).

## Proof of the normalization

The twisted automorphisms $a_i$ are block equivalences $Y_i\circ\theta\cong Y_i$
(`twistEquiv`). By the first result, the Levi identification with $a$ is $\bigotimes_i a_i$
on pure tensors, and the Levi identification with $\beta$ is $\bigotimes_i\beta_i$. Hence
$\prod_i\Omega_i(a_i y_i) = \prod_i\Omega_i(y_i)$, and
$\bigotimes_i q_i(a_i y_i) = \bigotimes_i\beta_i(q_i y_i)$. These are the two hypotheses
of `isNormalizedLeviQuotient_of_tprod`.
