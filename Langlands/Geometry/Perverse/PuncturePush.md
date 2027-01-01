# Compact bound on a smooth test scheme

The projection $p:X\to S$ is a relative affine line over a base smooth over
$E$, and $g:X\to Y$ pulls the chosen coordinate back from $Y$. Consider on
$Y$ the extension by zero from the punctured open of the restriction of $A$
twisted by the Kummer line. Pull the extension back by $g$ and tensor with
$P$. Assume $P$ is dualizable and trivialized by a finite étale surjection,
$g^*A$ has perverse degrees at most zero, and $g^*A$ is dualizable near the
zero section.

`le_puncturedPush` proves that the compact pushforward of this complex by
$p$ has perverse degrees at most zero. The proof pulls the punctured open
back using `existsChange`, which keeps the schemes separated and of finite
type. Composition of compact images and `openTwistIso` turn the desired
bound into the one in `le_kummerShriek_over` for $g^*A\otimes P$.
Dualizability near zero follows by `dualizable_pair`. To check the upper
bound on the punctured open, `le_tensor_trivial` uses preservation of stalk
vanishing under a twist trivialized on a finite étale cover. This applies
both to $P$ and to the pulled back Kummer line. Restriction to the open
between these twists preserves the upper bound by the immersion criterion.
