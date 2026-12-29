# The geometric preimage in the semidirect product

`geometricPreimage` proves [GeometricPreimageStatement](GeometricPreimage.md) by realizing the
preimage step of Kaletha, *Covers of reductive groups and functoriality*,
Construction 2.7.1, pp. 37–38, in the coordinates of Lemma 2.3.2, p. 21. This argument works over any
field. Surjectivity here concerns morphisms of schemes. The step on
rational points requires a separate factorization argument.

Use `TorusConjugation.exists_action` to obtain the action on all test
schemes. With the notation of `GeometricPreimage`, form $H=C\rtimes T$.
The first action identity makes $q(c,t)=p(c)j(t)$ a homomorphism.
The third identity shows that $u\mapsto(l(u)^{-1},d(u))$ is a
homomorphism, and the last two identities show it is central. Composing the
diagonal with $(c,t)\mapsto c^{-1}$ gives the closed immersion $l$.
Since this latter map from $H$ to $C$ is affine and hence separated,
the diagonal is a closed immersion. The image equals the kernel of $q$ on every test scheme.
Indeed, if $p(c)j(t)=1$ then $(c^{-1},t)$ gives a point of $U$ by the
defining pullback of the first maximal torus.

Now take $R=H\times_G S$ in group schemes. Its map to $H$ is a closed
immersion by base change. The diagonal just constructed lifts to $R$
with trivial projection to $S$, and remains central and closed. The
kernel equality for $R\to S$ follows from the one for $q$ by the
pullback square. The morphism $q$ is affine by affineness of the product
and separatedness of $G$. It is smooth by `derivedCoverTorusProductSmooth`
and surjective by surjectivity of the covering and of multiplication from
the derived group and the maximal torus. These properties pass to $R\to S$.

The central extension theorem `centralTorusExtensionStatement` now makes
$R$ a torus. The two coordinates on $H$ give the required maps on $R$.
The pullback of group schemes is a pullback of the underlying schemes
over the field, and the first coordinate satisfies the stated formula by
the semidirect product multiplication law.

## Sources

T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
