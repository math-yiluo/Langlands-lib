# Interpolation on the ranges of a fixed compact test

In the setting of the ordinary unitary coefficients of Arthur,
*A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12), one wants
test families which distinguish the labels and are closed under
products and adjoints. This is useful for the distributional comparison
in §10, pp. 144–146, Proposition 10.7. Here we derive interpolation for
the operators `corner` of `CompactProducts`.

Let $A$ be a bounded operator on a complex Hilbert space and
$V=\operatorname{ran} A$. The map `gram` is the restriction of
$P=AA^*$ to $V$. Its kernel there is zero because
$$
  \ker P=\ker A^*=V^\perp .
$$
If $V$ is finite-dimensional this gives the automorphism
$B=P|_V$ called `gramEquiv`. The same kernel calculation gives
$P=B\,\operatorname{pr}_V$ with the target included into the Hilbert
space. Thus to prescribe $T$ on $V$ as the restriction of $PDP$ it
suffices to prescribe the compression of $D$ to $V$ as
$B^{-1}TB^{-1}$. This also works when $V$ is zero.

Take a group with a second countable locally compact Hausdorff
topology and its Borel structure. Fix a measure finite on compact
sets and positive on nonempty open sets, injective labels for
unitary classes, and a compactly supported continuous function $k$.
At each class take $A=\pi(k)$ using this measure, and assume all these
operators have finite-dimensional range. For any finite set of labels,
`corner_interpolate` realizes the prescribed operators on those
ranges with a single function $f$ and $D=\pi(f)$, by applying
`compact_interpolate` to the adjusted operators above. `corner_mem`
places the full image of $PDP$ in the range of $A$. This interpolation
does not need invariance of the measure. The convolution and adjoint
identities in `CompactProducts` have their own invariance assumptions.
