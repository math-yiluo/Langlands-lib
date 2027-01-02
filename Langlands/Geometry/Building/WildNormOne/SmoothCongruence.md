# From a smooth test to depth one

Let $K=F^{\rm nr}$ and $O=\mathcal O_K$. For a group scheme $G$ over $K$,
`HasSmoothTest F G x` asks for a smooth $O$-algebra $A$, two $O$-algebra
maps $p,q:A\to O$ having the same residue map, and an affine point of $G$
over $K\otimes_O A$. Its evaluations at $p$ and $q$ must be the identity
and $x$, respectively. The definition uses `AlgHom.liftEquiv` to extend
both evaluations to the generic fibre and `rationalCoeffEquiv` to identify
rational points with affine points over $K$.

`SmoothCongruenceStatement` specializes to the norm-one torus of a finite
Galois field extension of $K$, with its affine and torus hypotheses. It
asserts that any point admitting such a test belongs to
`minimalCongruentPoints` at depth one.

This is the model-theoretic step of the upper-group argument in
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`.
The reason is the Néron mapping property in Kaletha–Prasad, *Bruhat–Tits
Theory* (2023), Proposition B.8.4, pp. 681–682. On extending the morphism,
the two sections have equal reduction. The first represents the identity,
so both pass through the relative identity component. Definition B.10.8(3),
p. 690, identifies the resulting congruence with depth one. In the Library
`minimalCongruentPoints_pnat` expresses the positive integral-depth rule.
The test therefore requires a morphism on the generic fibre of a smooth $O$-scheme,
beyond the two values of the field coordinate.
