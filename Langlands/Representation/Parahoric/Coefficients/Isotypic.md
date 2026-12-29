# Restriction of isotypic projectors

For a smooth irreducible $T$, `Coefficients.typeProjector hG T hT N`
is the canonical $T$-isotypic endomorphism of $N$ in the smooth category.
Here $G$ is a compact topological group of invertible pro-order over $k$.
The construction applies `Compact.SmoothMaschke.projector` using
`Compact.SmoothMaschke.isSemisimpleModule`. Its range is the sum of the
images of all intertwiners $T\to N$. It is natural and fixes every such
map. Two maps out of $N$ agreeing on every such image agree after
precomposition with the projector (`typeProjector_ext`), since their
equalizer contains this sum. This also proves `typeProjector_idempotent`.

Let $G,L$ be profinite of invertible pro-order and assume `D.IsProduct`
for `D : Parahoric.Pair ι`. If $M$ is simple over $L$, then $IM$ is
simple over $G$. For any smooth $N$ write $p$ for its $IM$-isotypic
projector and $q$ for the $M$-isotypic projector on $RN$. Then

$$
   R(p)=q,\qquad e_U e_V(p x)=q(e_U e_V x).
$$

These are `res_typeProjector` and `project_typeProjector`, with the
vector identity interpreted in $RN$. `fdRes_typeProjector` gives the
morphism equality in the finite-dimensional full subcategory.

To prove $qR(p)=R(p)$, transpose by $R\dashv I$ and test on each map
$b:IM\to N$ by `typeProjector_ext`. This reduces to $qR(b)=R(b)$,
which follows after precomposition with $M\simeq RIM$. For
$R(p)q=q$, test on each map $a:M\to RN$. It comes from some $b:IM\to N$
by $I\dashv R$, and $pb=b$. Naturality of $q$ gives commutation with
$R(p)$, proving equality. Naturality of `project` gives the vector formula.

This adapts `Langlands.Representation.Parahoric.Isotypic` using the
field-valued projectors of `Langlands.Representation.Compact.FieldIsotypic`.
The identity is derived from the adjunctions and simple correspondence
compared with Dat, arXiv:math/0607405v1, Corollaire 2.9, §2, pp. 7–8,
and Crisp–Meir–Onn, arXiv:1607.04486v1, Theorems 2.15(2–3), pp. 9–10,
and 2.20(1–2), p. 12. The proof requires no character formula, splitting
hypothesis, commutation of the two averages or compatible normal basis.
