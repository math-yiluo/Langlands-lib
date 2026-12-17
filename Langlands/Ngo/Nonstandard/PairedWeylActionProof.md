# Equivariance under the twisted Weyl group

`Langlands.Ngo.Nonstandard.pairedWeylAction` proves
[`PairedWeylActionStatement`](PairedWeylTwist.md) for every test scheme.
This is the action compatibility in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§1.12.4–6, pp. 24–25, after twisting as in §1.3.3, p. 11
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Write $W,V$ for the two twisted Weyl schemes and $X,X'$ for the twisted
Cartans. The comparison $g:X\to X'$ and the group scheme isomorphism
$p:W\to V$ are given with their chart formulas.

## Testing equality on constant labels

The lemma `weylProduct_ext` compares two maps $\alpha,\beta:W\times_S Y\to Z$
over $S$. Suppose they agree on all pairs $(w_s,x)$, where $w_s$ has constant
Weyl label $w$ in a frame $s$ and $x$ is an arbitrary point of $Y$ on the
same test. By `EtaleRightTorsor.hom_ext` it suffices to compare the composites
with every $k:U\to W\times_S Y$ for which there is a frame $s$ on $U$.

Let $C$ be the constant group scheme of the first Weyl group. Write the
first coordinate of $k$ as the image under the chart at $s$ of a section
$v:U\to C$, and write $y$ for the second coordinate. On $C\times_S U$, form
$$
 l=\bigl(\operatorname{chart}_{\mathrm{pr}_2^*s}(\mathrm{pr}_1),
           y\circ\mathrm{pr}_2\bigr).
$$
On the copy of $U$ indexed by $w$ the first coordinate has constant label
$w$ by naturality of the chart. Thus $\alpha\circ l=\beta\circ l$ by
[`ConstantFinite.component_ext`](../../GroupScheme/ConstantFinite.md).
Pulling back along $(v,\mathrm{id}_U)$ recovers $k$ by naturality again.
This proves the criterion even when $v$ takes different labels on different
parts of $U$.

## Comparing the actions

Apply the criterion with $Y=X$ to the morphisms
$$
 g\circ\operatorname{act}_W,\qquad
 \operatorname{act}_V\circ(p\times_S g).
$$
For a constant label the formula `IsWeylTwistIso` gives $p(w_s)=e(w)_s$.
Now [`pairedWeylAction_point`](PairedPointedMonodromyProof.md) applies using
the unit hypothesis on the second lattice index, the rational intertwining
identity and the paired twist comparison. This proves equality of the two
morphisms. Precomposing with any pair $(w,x)$ of test points gives
$g(w\cdot x)=p(w)\cdot g(x)$.
