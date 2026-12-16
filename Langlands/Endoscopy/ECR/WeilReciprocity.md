# Pulling field characters back to the Weil group

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [§1.6 and Lemma 4.1.2](https://arxiv.org/abs/2410.13504v3), use characters of the extension field's multiplicative group as Weil characters. This module implements that operation in the quadratic nonarchimedean setting of `WeilPullback`, given a normalized reciprocity family in the common closure.

For a chosen lift $s$ outside $W_E$, `fieldAction` restricts $s^{-1}$ to $E$. This order agrees with the action $w\mapsto s^{-1}ws$. The kernel of restriction is $W_E$, so the field automorphism is nontrivial and independent of the lift. Its square is trivial because $W_E$ has index two. The theorem `reciprocity_action` applies equivariance of `reciprocityUnits` under Weil conjugation.

Given a multiplicative identification of $E^\times$ with the catalog units that carries this automorphism to catalog conjugation and pulls catalog characters back to continuous characters, `WeilPullback.ofReciprocity` composes it with reciprocity. Equivariance and continuity give the two required properties. The resulting character agrees with `weilCharacter` by evaluation. Existence of the normalized family and the catalog identification are separate inputs.
