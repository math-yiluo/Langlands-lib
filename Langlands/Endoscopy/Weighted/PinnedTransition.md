# A rank-one transition for pinned cells

Let $a$ be a simple root of a split pinning and let $x_a,x_{-a}$ be
the linked root maps of `KostantRootMaps`. `PinnedTransition.representative`
uses the negative-positive-negative word
$n_a=x_{-a}(-1)x_a(1)x_{-a}(-1)$. For $t\ne0$, `step` is the product
$m_a(t)=a^\vee(t)n_a$. Choosing this order of the root maps makes the
rank-one computation valid without a bound on the characteristic.

The arguments adapt `KostantCorrectionRankOne`,
`KostantCorrectionTransport` and `KostantCorrectionChamber` to this
representative. The Gauss relation with parameters $t$ and $1-t^{-1}$,
together with the weight $-2$ of the negative root under the coroot, gives
$$
m_a(t)=x_{-a}(-t^{-1})x_a(t)x_{-a}(-t^{-1}).
$$
The lemma `factor` cancels the first factor by multiplication on the left.
`translate` constructs the reflected regular Cartan point using the
reflection on the torus and shows that $m_a(a(H))$ carries its vector
back to $H$. Indeed the normalizing element acts by the reflection, and
the torus fixes $H$. The same normalizer identity gives
`conjugate_coroot` by applying the reflection formula on cocharacters.

Finally, `root_common` shows that a root subgroup of positive depth in
the negative chamber and strictly positive wall degree lies in both
$U^-$ and $m_a(t)U^-m_a(t)^{-1}$. The wall condition excludes $-a$,
so the reflected root is still negative. Torus normalization of the
root subgroup and the action of $n_a$ give the second inclusion.
