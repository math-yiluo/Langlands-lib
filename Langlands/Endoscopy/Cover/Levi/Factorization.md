# Factoring the full torus L-embedding through the covered Levi

`LeviFactorizationStatement` gives the composition argument for Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. 148 (2026), Lemma 6.4.3(2)–(3), pp. 1283–1284, with the aligned
representatives of Proposition 6.3.1, p. 1282. It also spells out the
change of coordinates needed for the conjugacy classes.

The formulation works over a topological group `W` mapping to `Γ`.
`S` denotes the ordinary Levi extension, with dual group `D` and
splitting in `A`. `T` is the ambient extension with dual group `H`.
Write \(i\) and \(j\) for the dual torus and Levi maps. The three
cocycles in the application are

| Lean | cocycle | coefficients |
|---|---|---|
| `u` | \(t_{S,M}\) | dual torus |
| `v` | \(t_{S,G}\) | dual torus |
| `t` | \(t_{M,G}\) | dual Levi centre, via `A.center` |

Here `v` uses all the roots of the torus in the ambient group. The
complement of the Levi roots occurs in the distinct point lift of
Lemma 6.4.2.

Take the covered Levi embedding `η` with section `n` as in
`IsLeviEmbedding`. Let `k` be the normalized lift \(n(\sigma_{S,M})\)
in `D`. The two continuous torus homomorphisms `U` and `V` are given
in their respective ordinary targets by
\[
 U(z,w)=i(z) k(w)\,\mathrm{spl}_M(w),\qquad
 V(z,w)=j(i(z) k(w))\,n(w).
\]
Kernel inclusions are understood. The formula for `V` uses the pinned
product \(n(\sigma_{S,G})=n(\sigma_{S,M})n(\sigma_{M,G})\), and `V`
is injective. These aligned formulas are inputs. Constructing the
pinning and the original torus homomorphisms is separate.

The assertion gives the factor identity \(i(v)=A.center(t)i(u)\)
over `W` and a unique continuous injective homomorphism `α` into the
covered Levi over `W` with the coordinates of `U` on the underlying
space. It restricts to `i` and satisfies \(\eta\circ\alpha=V\).
Thus the two different source laws of `U` and `α` are essential.

For a second choice, write \(p,r,c\) for the changes of torus-to-Levi,
torus-to-ambient and Levi-to-ambient coordinates. The comparison takes
as inputs a Levi transition `e` given by `c`, the identity
\(i(r)=A.center(c)i(p)\), and conjugations of `U` and `η` by \(m\in D\)
and \(g\in H\) after transition. The conclusion compares `α` after
the change \(z\mapsto zr(w)\) by conjugation by \(m\), and the composite
by conjugation by \(g\,j(m)\). The statement uses only the displayed
coordinate identities for these changes, so it also applies to any
choices for which these identities hold.
