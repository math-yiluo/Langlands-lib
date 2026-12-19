# Ordinary tensor factors with finite right level

For a smooth compactly supported archimedean kernel $\varphi$ and a compact locally constant finite test $b$, `kpJointRootTensor` is the adelic tensor $u$ of `kpJointArchRoot` applied to $\varphi$ with $b$, transported to the scheme points of $\mathrm{GL}_2$. The lemmas `regular` and `left` give the adelic test condition and left invariance by the standard compact at infinity. The latter follows by projecting left translation to each factor and using the compact average in the archimedean kernel.

Write $T$ for the ordinary integrated action of $u$ and $X$ for the integrated action of its infinite factor, with any chosen infinite Haar measure. The lemma `right_factor` constructs a second adelic test $v$, also left invariant by the standard compact at infinity, and $z\in\mathbb C$ with
$$
 T X^* = z T R(v)^* .
$$
Here $R(v)$ denotes the ordinary integrated action. This supplies two test functions for use with cutoff expansions.

The construction uses a compact open subgroup $U$ fixing $b$ on the right. Haar measure is preserved by right translations in the compact image of $U$. Consequently $T R(k)=T$ for every $k$ in that image. Unitarity puts the range of $T^*$ in the fixed space, giving $T P_U=T$ for the orthogonal projection $P_U$. Take $v$ with the same infinite factor and finite part the indicator of $U$. By `kpAmbientLevelTensor_action`, $R(v)=c X P_U$ for some nonzero $c$. Taking adjoints gives the equality with $z=1/\overline c$.
