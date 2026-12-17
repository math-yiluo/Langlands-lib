# Split cameral transfer over the ambient regular open

`Langlands.Ngo.cameralTransferRegular` proves
`Langlands.Ngo.CameralTransferRegularStatement`. For finite reduced root data
on the same pair of finite free lattices, a root subdatum $H$ of $G$, and a
field of good characteristic for both bases, it applies to every affine test
$A$ for $H$ on which the ambient discriminant is a unit. The discriminant of
$H$ is then a unit, and restriction is bijective both on fixed points and on
the subgroups defined by the root condition.

This is the split affine comparison underlying Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Lemma 1.9.2
(p. 19) and the proof of Proposition 2.5.1 (pp. 37–38). The proof here uses
the coordinate algebras of the covers. Its scope ends with the two maps on
affine tests. The identification with regular centralizers and the descent
to outer forms are separate questions.

## Splitting the cover

Write $B$ for the common toral algebra, $W=W_G$, $V=W_H$, and
$i:V\hookrightarrow W$ for `weylInclusion`. The factorization in
`toralTransferFinite`, applied to a complementary half supplied by
`complementaryRoots`, expresses the image of the ambient discriminant as the
discriminant of $H$ times a signed square. Applying the structure map to $A$
proves the unit assertion.

Let $R=B\otimes_{B^W} A$, $S=B\otimes_{B^V} A$, and let $q:R\to S$ be
`transferRing`. For each $w\in W$ define $f_w(t)=q(w^{-1}t)$, acting on the
first tensor factor. This is `coord`. Each $f_w$ preserves the image of $A$
and is surjective, since $b\otimes a$ lifts to $w(b)\otimes a$.

The kernels for distinct left cosets of $i(V)$ are comaximal. Otherwise a
maximal ideal containing both kernels gives, after passing to an algebraic
closure of its residue field, a point $x$ of $R$ killing both. Write $y$ for
its restriction to $B$. For $r\in B^V$, the elements $w(r)\otimes 1$ and
$1\otimes r_A$ have the same image under $f_w$, where $r_A$ denotes the image
of $r$ in $A$. Thus if $x$ kills the kernels for $w,v$, the points $y\circ w$
and $y\circ v$ agree on $B^V$. Both discriminants remain nonzero in the
field. By `toralRegularPoints` for $H$, some $d\in V$ satisfies
$y\circ w\circ i(d)=y\circ v$. The same theorem for $G$ gives uniqueness
of the translate of $y$ over $B^W$, so $wi(d)=v$.

Choose one representative per coset. The Chinese remainder theorem now gives
a surjection $R\to\prod_{W/i(V)} S$. Base changing the bases supplied by
`toralCoverFree` shows that the two sides are free over $A$ of equal finite
rank $|W|=[W:i(V)]\,|V|$. In `tensor_crt` an identification of these free
modules turns the map into a surjective endomorphism, which is injective by
`Module.End.injective_of_surjective`. This proves the splitting over $A$
itself, including when $A$ contains nilpotents.

## Lifting equivariant points

Given a $V$-equivariant character point $a:X\to S^\times$, prescribe
$f_w(b(x))=a(w^{-1}x)$ at the chosen representatives. The splitting gives
unique values in $R$. Since $f_{wi(d)}=d^{-1}f_w$ and $i(d)$ acts on $X$
as $d$, equivariance of $a$ extends the formula to every $w$. Joint
injectivity gives $b(0)=1$ and $b(x+y)=b(x)b(y)$. Hence the values are units,
with inverses $b(-x)$. The identity $f_w(gt)=f_{g^{-1}w}(t)$ gives
$b(gx)=g b(x)$ by the same joint injectivity, and $f_1=q$ gives restriction
back to $a$. Conversely every equivariant lift must satisfy the prescribed
formula, proving uniqueness. This proves bijectivity of `transferPoints`.
Finally `transferRootPoints_bijective` applies because the ambient unit
condition already forces every ambient fixed point to satisfy the root
condition.
