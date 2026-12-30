# Root lifts of a chart reflect the embedded torus

The theorem `Facet.rootLiftReflection` shows that a lift of a root acts on the embedded torus by the corresponding reflection. To see the rank-one calculation, consider $\mathrm{SL}_2$. The element $n=x(1)\,y(-1)\,x(1)=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ conjugates $\mathrm{diag}(t,t^{-1})$ to $\mathrm{diag}(t^{-1},t)$. The proof here derives it from the rank-one relation of a pair of root maps. It uses no matrix model.

## Statements about a root index of a split pinning

Let $p$ be a split pinning of a group scheme $G$ over a field $k$, with torus $T$, inclusion $T\to G$ and root index $j$. Write $\alpha$ and $\alpha^\vee$ for its root and coroot.

- `rootIndex_pairing_two` proves that $\langle\alpha,\alpha^\vee\rangle=2$ for the lattice pairing of $T$. The proof goes through the pinning's identification of the lattice pairing with the root datum (`p.isRootDatum`).
- `rootIndex_reflection_eq_comp` shows that the reflection $s_\alpha$ of the root datum acts on characters by precomposition with the torus endomorphism $\mathbf 1-\alpha^\vee\circ\alpha$, i.e. $t\mapsto t\cdot\alpha^\vee(\alpha(t))^{-1}$.

## The conjugation identity

Let $x$ and $y$ be root maps $\mathbb G_a\to G$. Assume $x$ is torus-equivariant of weight $\alpha$, $y$ is torus-equivariant of weight $-\alpha$, and the two satisfy the rank-one relation for $\alpha^\vee$ on every test scheme (`RootCell.RelationOver`). Put $n=x(1)\,y(-1)\,x(1)$.

`rootTriple_conjugates` shows $n\,t\,n^{-1}=t\cdot\alpha^\vee(\alpha(t))^{-1}$ for every point $t$ of $T$ over a test scheme $Z$. Put $v=\alpha(t)$, a unit of $\Gamma(Z)$.

1. The rank-one relation gives the Gauss decomposition $x(a)\,y(b)=y\big(b/(1+ab)\big)\,\alpha^\vee(1+ab)\,x\big(a/(1+ab)\big)$ whenever $1+ab$ is a unit.
2. Equivariance of $x$ and $\langle\alpha,\alpha^\vee\rangle=2$ give $\alpha^\vee(v)\,x(v^{-1})\,\alpha^\vee(v)^{-1}=x(v)$.
3. For an arbitrary unit $v$, `rootTriple_scale` combines these identities via `rankOne_scaled_word` to give $x(v)\,y(-v^{-1})\,x(v)=\alpha^\vee(v)\,n$.
4. For $v=\alpha(t)$, equivariance of $x$ and $y$ shows that the left side is $t\,n\,t^{-1}$. Hence $t\,n\,t^{-1}=\alpha^\vee(v)\,n$, which rearranges to the claim.

`simpleRootTriple_conjugates` is the same identity for rational points, that is, for points over the affine test scheme of $k$ itself.

## Reflection in chart coordinates

`rootLiftReflection` unpacks a root lift `C.IsRootLift a c n` of the chart `C`. This gives root maps $x$ and $y$ of $\pm\alpha$ for the index $j$ that corresponds to $a$, and $n=g\,\iota(x(1)\,y(-1)\,x(1))\,g^{-1}$, where $g$ is the chart element `C.g` and $\iota$ the base-change equivalence on points.

For a torus point $t$, take $t'=(\mathbf 1-\alpha^\vee\circ\alpha)(t)$. Conjugating `simpleRootTriple_conjugates` by $g\,\iota(\cdot)\,g^{-1}$ gives $n\,\mathrm{point}(t)\,n^{-1}=\mathrm{point}(t')$. Two identities give the formula for the characters of this point.

- The value of a character at $t'$ is the value at $t$ of the precomposed character, which is the reflected character by `rootIndex_reflection_eq_comp`.
- The Levi coordinates of the chart carry the reflection $s_a$ of the based datum to the reflection of the pinning (`LeviCoordinates.reflection`).
