# Exactness and irreducibility for regular Ext on finite length

For a connected reductive group over a nonarchimedean local field, use the
finite-length category of smooth complex representations of its rational
points. Given a maximal split torus and the degreewise finite-length property,
write $B$ for `rationalBernsteinAction`.

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinExactStatement`
asks for additivity and complex linearity on morphisms of the opposite category,
exactness and preservation of irreducibility. In particular, for any two
composable maps $X\xrightarrow{f}Y\xrightarrow{g}Z$ forming a short exact
sequence, the reversed sequence with maps $B(g),B(f)$ must be short exact.
Both tests use `SmoothRep.IsShortExact` on the underlying intertwining maps.
The irreducibility test also uses the underlying smooth representations.

Bernstein, *Representations of p-adic Groups*, notes by Rumelhart, §5.1,
Theorem 31(1) and the following remark, p. 100
(`bernstein-rumelhart-1992-representations`), gives the exactness and
irreducibility claims. See also Cheng and Kaletha (`cheng-kaletha-2607-10660-v1`),
Proposition 2.5.3(4), p. 12. Linearity records the complex-linear structure
of regular Ext under the restriction and finite sum. This file states the
properties without proving them.
