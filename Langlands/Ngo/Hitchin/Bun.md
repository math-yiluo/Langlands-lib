# Bundles over a family of curves

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §§4.2.1–4.2.2 on p. 57, uses the stack of $G$-bundles on $X$.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

For $X$ and $S$ over $B$ and a group scheme $G$ over $X$, `familyGroup X G S`
is the pullback of $G$ to $Y=S\times_B X$. `Bun X G S` is the groupoid of
scheme torsors for this group on $Y$ with fppf structure morphism.
`Langlands.GroupScheme.FppfTorsor` uses a left action, with the right action
obtained by inversion. The arrows are equivariant isomorphisms. For affine
$G$ the pulled-back group is affine over $Y$ by base change, and `Bun.affine`
applies the descent of affineness for a torsor.

This describes the fibres of the moduli problem. It does not assert that
they have been assembled into an algebraic stack.
