# Scalar quotients of the full and special orthogonal centralizers

`Langlands.Endoscopy.Real.orthogonalBlockQuotient` proves
[`OrthogonalBlockQuotientStatement`](OrthogonalBlockQuotientStatement.md).
For a given decomposition `D` into distinct irreducible orthogonal blocks,
the full and special centralizers both project onto their occurrence
quotients. Each projection kills exactly the two scalar isometries $I$ and
$-I$. The projections commute with inclusion.

## Signs and the full quotient

Put $F=D.\mathrm{family}$ and $A=(\mathbf Z/2)^\iota$. By
[`orthogonalBlockCentralizer`](OrthogonalBlockCentralizerProof.md),
$F.\mathrm{relations}=0$, the all-ones vector $z$ has additive determinant
zero, and there is an isomorphism $E$ from $A$ in multiplicative notation
to the full centralizer. Write $E(a)$ for `E (ofAdd a)`.

The sign isomorphism $s$ sends $0$ to $1$ and $1$ to $-1$. These two cases
in the coordinate formula for $E(a)$ give `D.ActsBy (E (ofAdd a)) a`.
Conversely, if $g$ acts by $a$, then $gx$ and $E(a)x$ agree in every
block coordinate for every vector $x$. Injectivity of `D.coord` and
extensionality give $g=E(a)$. Bijectivity of $E$ now gives existence and
uniqueness of the sign vector.

Let $q$ be `F.centralRelations.mkQ`. The full projection is
$p=q\circ E^{-1}$, with $q$ written multiplicatively. Every quotient class
has a representative $a$, hence a preimage $E(a)$. On that preimage,
`evenProjection` gives the additive determinant of $a$ in multiplicative
notation. Applying $s$ recovers `parameterComponent` by the determinant
formula for $E$.

Since the occurrence relations vanish, `occurrence_scalar_kernel` gives
$q(a)=0$ exactly for $a=0$ or $a=z$. We have $E(0)=I$ and $E(z)x=-x$
for every $x$. By extensionality the latter action characterizes $E(z)$,
so injectivity of $E$ identifies both directions of the kernel formula.

## Restriction and uniqueness

`special_iff` tests both sides of the square on the same vector $a$.
The element $E(a)$ belongs to the special group exactly when
$a\in F.\mathrm{plus}$, which means that its additive determinant is zero.
This is also the condition that $p(E(a))$ belong to the kernel $K$ of
`evenProjection`. Restricting $p$ gives a homomorphism $R$ from the special
centralizer to $K$. It is onto because any full preimage of a class in $K$
is already special. This works even when every block has even dimension.

In multiplicative notation, the equivalence from
[`Packet.evenComparison`](../Packet/EvenComparison.md) gives
$k:F.\mathrm{SOEven}\simeq K$. Forgetting membership in $K$ gives
`F.evenMap`. Thus $p_0=k^{-1}\circ R$ is onto and satisfies

$$
F.\mathrm{evenMap}(p_0(g))=p(\mathrm{includeSpecial}(g)).
$$

Injectivity of $k$ reduces the kernel test for $p_0$ to the full kernel
test. The inclusion is injective and preserves the underlying action on
vectors, so the same two scalars occur. Finally, any other full projection
satisfying the sign rule agrees with $p$ on every $E(a)$. The square then
forces equality of the special projections by injectivity of $k$.

The occurrence coordinates and even orthogonal quotients are those of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.5,
pp. 20–21 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparison concerns the centralizers used in Appendix E.1, pp. 195–197,
under the supplied block hypothesis. It requires no outer stability or
surjectivity of the determinant.
