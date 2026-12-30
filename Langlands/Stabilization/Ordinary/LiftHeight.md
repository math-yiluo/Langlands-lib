# Extending a test across the height condition

For a component of the product of local groups, let $X$ be its point group
and $D$ the subgroup in the height domain. `Split` records a continuous
homomorphism $h$ to a real coordinate space with kernel $D$ and a continuous
central homomorphism $s$ back to $X$ satisfying $h(s(h(x)))=h(x)$. Only the
restriction to the image of $h$ needs to be a section. On a compact subgroup
every coordinate of $h$ attains its maximum. Translating a maximizer by a
subgroup element and its inverse shows that coordinate vanishes on the
subgroup. Thus every compact subgroup lies in $D$.

Centrality makes $r(x)=x s(-h(x))$ a homomorphism. It is continuous and fixes
$D$. For a smooth, compactly supported function $b$ on the coordinate space
with $b(0)=1$, `Cut.extend` is the linear extension

$$
  f \longmapsto \bigl(x\longmapsto b(h(x)) f(r(x))\bigr).
$$

It intertwines translation on either side by elements of $D$. If $C$ is a
compact set of representatives up to left translation for the nonzero values
of $f$, the image of $C\times\operatorname{tsupp}(b)$ under
$(y,t)\mapsto y s(t)$ works for the extension with the same translating group.

`exists_split` constructs the data from the height description in
`Geometric.HeightInsertionProof`. Choose a global component lifting the local
labels. Project its character logarithm onto a complement of the range of
the map from the central torus, then use a basis of the ambient real
character dual for coordinates. This gives precisely the required kernel.
Following the split torus construction of `Geometric.UnipotentHeightCorrection`
and `Geometric.CentralHeightLift`, restrict `PositiveRealTorus.logSection`
to the places in the product. Its image is central. All infinite places are
present and its finite entries are identities, so adelic insertion recovers
the section. The character logarithm of that section recovers the entire
input vector. Idempotence of projection now gives the section identity for
$h$.
