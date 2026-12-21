# Irreducibility of the terminal cokernel of an index-two extension

This file proves that the terminal cokernel of the normalized induction–Jacquet complex,
with the action of an index-two extension built in [Extension](Extension.md), is
irreducible. It covers the case in which the restriction to the subgroup is reducible, as
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), Appendix B, §B.5. The irreducibility
of the terminal cokernel of an irreducible representation of the subgroup (the connected
Aubert theorem) enters as a hypothesis, and so does the fact that the terminal cokernel
detects conjugation by the involution.

## Linearity of the terminal map

For the complex of [Complex](../General/Complex.md) on any group:

- `terminalMap_add`, `terminalMap_zero`: the terminal map of a sum of morphisms is the sum,
  and that of zero is zero. Both are read off from the additivity of
  `Complex.terminalFunctor` (`terminalFunctor_additive` in
  [TerminalLinear](../General/TerminalLinear.md)).
- `terminalMap_id_apply`, `terminalMap_comp_apply`: pointwise forms of `terminalMap_id` and
  `terminalMap_comp`.

## Setting

The section `Terminal` has the same data as the section `Complex` of
[Extension](Extension.md). `D : IndexTwo H` is index-two data for an open subgroup `H` of `X`.
The removed-root families `P`, `M`, `U` of subgroups of `H` come with a `FamilyTwist F`
whose automorphism is conjugation by `ε` (`hF`), and `F.a` is involutive (`ha`). `A` is a
smooth representation of `H` with an involution `E` semilinear along `F.θ`
(`hE`, `hEE`).

- `extension` is the representation of `X` on `A` in which `ε` acts by `E`
  (`IndexTwo.extend`).
- `restrictHom j` is a morphism `j : W ⟶ A` of smooth representations of `H`, viewed as an
  intertwiner into the restriction of `extension` to `H`.

## Splitting off a piece

Let `j : W ⟶ A` be such that the column \((x,y)\mapsto j(x) + E\,j(y)\) of
[IndexTwoPieces](IndexTwoPieces.md) is bijective. Then `exists_splitting` provides a
morphism `p : A ⟶ W` (the first coordinate of the inverse of the column) with
\[
  p\circ j = 1,\qquad p\circ E\circ j = 0,\qquad j\,p + E\,j\,p\,E = 1 .
\]
`p` is a morphism because \(g\in H\) acts on the column by
\((x,y)\mapsto(\rho(g)x,\rho(\theta g)y)\) (`IndexTwo.column_act`). The three identities
follow from `IndexTwo.column_swap`.

Let `J` and `Q` be the terminal maps of `j` and `p` and `T` the terminal twist of `E`
(`terminalTwist`). `terminal_split` uses only the third identity \(jp + EjpE = 1\) and shows
\(JQ + TJQT = 1\) on the terminal cokernel in any degree `k`: the morphism
\(m = E\,(jp)\,E\) satisfies \(jp + m = 1\), naturality of the terminal twist
(`terminalMap_terminalTwist`) gives \(T\circ \mathrm{terminalMap}(m) =
\mathrm{terminalMap}(jp)\circ T\), and \(T^2 = 1\) (`terminalTwist_terminalTwist`).
Additivity of the terminal map then gives the identity.

`terminalColumn_bijective` transports the splitting to the terminal cokernels in any degree
`k`. The map \((y_1, y_2)\mapsto J y_1 + T(J y_2)\) is bijective, with inverse
\(z\mapsto (Qz, Q(Tz))\). The proof uses:

- \(QJ = 1\), by `terminalMap_comp` and `terminalMap_id`;
- \(QTJ = 0\): naturality of the terminal twist (`terminalMap_terminalTwist`) rewrites
  \(TJ\) as the terminal twist of \(E\circ j\), and then \(Q\) of that as the terminal twist
  of \(p\circ E\) applied to the terminal map of the zero morphism, since \(pEj=0\);
- \(T^2 = 1\) (`terminalTwist_terminalTwist`);
- \(JQ + TJQT = 1\) (`terminal_split`).

`terminalRestrictHom j k` is `J` as an intertwiner into the restriction of
`terminalExtension` to `H`. Since `ε` acts on the terminal cokernel by `T`
(`terminalExtension_epsilon`), its column in the sense of
[IndexTwoPieces](IndexTwoPieces.md) is the map above.

## The theorem

`terminalExtension_isIrreducible`: suppose `extension` is irreducible and admissible, and
`j : W ⟶ A` is a nonzero morphism from an irreducible smooth representation `W` of `H`.
Fix a degree `k` and assume:

- `hsimple`: the terminal cokernel of `W` in degree `k` is irreducible;
- `hconj`: if the terminal cokernel of `W` admits a nonzero linear map `e` with
  \(e\circ\rho(g) = \rho(\varepsilon g\varepsilon)\circ e\), then so does `W` itself.

Then `terminalExtension` in degree `k`, the representation of `X` on the terminal cokernel
of `A`, is irreducible. The proof splits into two cases.

- If `j` is surjective, it is bijective (Schur), so its terminal map is bijective with
  inverse the terminal map of the inverse morphism. The terminal cokernel of `A` is then
  irreducible under `H`, hence under `X` (`IndexTwo.isIrreducible_of_comp`).
- Otherwise, the column of `j` is bijective (`IndexTwo.column_bijective`), so
  `exists_splitting` and `terminalColumn_bijective` make the terminal column bijective. A
  nonzero `e` as in `hconj` would give a nonzero `f` on `W` with
  \(f\circ\rho(g) = \rho(\varepsilon g\varepsilon)\circ f\), which
  `IndexTwo.eq_zero_of_column` excludes for the irreducible admissible `extension`. So
  `IndexTwo.isIrreducible_of_column` applies to the terminal cokernel.

Mathematically, `W` is an irreducible constituent of the restriction of an irreducible
representation of `X`, and `k` is the terminal degree of the cuspidal support of `W`.
`hsimple` is then the irreducibility theorem for the connected group. `hconj` holds
because the Aubert involution of the connected group is injective on the Grothendieck
group and commutes with conjugation by `ε`.
