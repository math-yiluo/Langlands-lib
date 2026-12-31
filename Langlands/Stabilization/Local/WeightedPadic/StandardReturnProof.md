# Naturality of the continued return across twists

`standardReturn` proves `StandardReturnStatement` of `StandardOperatorLaws`.
For the rational twisted chambers $P,Q,T$, let $A,A'$ denote the standard
families from $P$ to $Q$ and back, and $D,D'$ those from $P$ to $T$ and back.
At each $s$ in the common regular set $S$, the proof takes
\[
 Y=A'(s)A(s),\qquad Z=D(s)Y D(s)^{-1}.
\]
Then $D(t)Y=ZD(t)$ and $D'(t)Z=YD'(t)$ for **every** $t\in S$. The construction
allows a reducible tempered inducing representation and independent quotient
measures. It uses no openness or density of $S$.

## Testing the return

The chamber inclusions, origins and compact subgroups agree, and the level
lies in their common compact subgroup. `StandardChart.Return.block_scalar`
works with just the corresponding two charts and level conditions. It chooses
cocharacter presentations and a larger compact open subgroup $K$ for the
common compact pictures. Containment of the level in $K$ gives flatness in
both charts. Use `commonStart` for the forward integral. For the reverse
integral use `StandardChart.Return.starts` from `ReturnContinuation`
with the same Levi representative, equivalence and lift $\varphi$. For each
direction the continuation region works for both the inducing representation
and any irreducible admissible unitarizable image, after pullback by the
Levi equivalence.

Fix an intertwiner into such an irreducible representation. Let $G$ be its
pointwise map on the source compact picture, and let $I,I'$ pack the two
fixed spaces. For every imaginary twist $b$, its lift is unitary because
evaluation of the lift is monomial in the twist. Thus `projected_scalar`
from `ReturnScalar` applies to the two full numerators $P_b,P'_b$ there.
It gives $G P'_b P_b=c_b G$ even when the full continued operators have
exceptional parameters.

## Passing to the chosen fractions

Write $N_b,N'_b$ for the numerators of the fractions defining $A,A'$.
By `compare_num` from `ReturnBlock`, on the intersection of two open dense
sets of imaginary parameters we have
\[
 I'N_b=a_b P_b I,\qquad I N'_b=a'_b P'_b I'.
\]
Consequently $G I N'_b N_b=a'_b a_b c_b G I$ there. `block_limit` extends
proportionality to every $b$ by `scalar_of_dense`. Indeed, the two block
numerators vary continuously, and every linear functional composed with
$G I$ is continuous on the finite-dimensional source. This second density
argument takes place on the twisted parameter space, after the scalarity
argument on the full unitary torus.

At $s$ multiply by the two inverse block denominators to recover the given
operators. Thus $G I (Yx-cx)=0$ for one scalar $c$ depending on the test
and $s$. Evaluation on the chart compact subgroup using `cpt_input`, then
`test_zero`, gives pointwise vanishing on the group. This is precisely the
hypothesis of `transport` from `ReturnKernels`, which proves both identities
by preserving the kernels of all these tests and using their separation
property. The scalar may vary with the irreducible test while $Z$ is fixed.
