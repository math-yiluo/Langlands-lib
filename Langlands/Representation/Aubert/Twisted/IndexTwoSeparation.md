# Separation by the terminal cokernel of an index-two extension

This file proves that the terminal cokernel of the normalized induction–Jacquet complex,
with the action of an index-two extension `X ⊃ H` built in [Extension](Extension.md),
separates irreducible representations of `X`. This is the separation statement of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), Appendix B, §B.5, for the full group
\(\tilde G = G\rtimes\langle\theta\rangle\). It also covers the case in which the restriction to
`H` is reducible. The connected statement enters as a hypothesis: a nonzero map between
terminal cokernels of irreducible representations of `H` comes from a nonzero map between
the representations themselves.

## Setting

The section `Separation` has the data of the section `Terminal` of
[IndexTwoTerminal](IndexTwoTerminal.md), for two smooth representations of `H`. These are
`A` with an involution `E` and `B` with an involution `E'`, both semilinear along the
conjugation `F.θ` by `ε`. `extension` denotes the representation of `X` on `A` (or `B`) in
which `ε` acts by `E` (or `E'`). `terminalExtension … k` is the action of `X` on the
terminal cokernel in degree `k`. `χ = D.character` is the quotient character
`X → X/H ≅ {±1}`.

## Auxiliary statements

- `hom_injective`: a nonzero morphism out of an irreducible representation is injective.
- `exists_retraction`: let `extension A E` be irreducible and let `j : W ⟶ A` be a nonzero
  morphism from an irreducible `W`. Then there is a morphism `p : A ⟶ W` with
  \(p\circ j = 1\) such that, in every degree `k`, a terminal vector `y` of `A` with
  \(Q y = 0\) and \(Q(T y) = 0\) is zero. Here `Q` is the terminal map of `p` and `T` the
  terminal twist of `E`. There are two cases.
  - If `j` is onto, it is bijective and `p` is its inverse, so \(y = J(Q y)\), where `J` is
    the terminal map of `j`.
  - Otherwise the column of `j` is bijective (`IndexTwo.column_bijective`), and `p` is the
    retraction of `exists_splitting`. Then \(y = J(Qy) + T(J(Q(Ty)))\) by `terminal_split`.
- `restrictMap`: a linear map `A → B` commuting with `H` is an intertwiner between the
  restrictions of the two extensions to `H`.

## Separation up to the quotient character

`terminalExtension_equiv_or`: let `extension A E` and `extension B E'` be irreducible. Let
`j : W ⟶ A` and `j' : W' ⟶ B` be nonzero morphisms from irreducible representations of
`H`, and fix a degree `k` in which the terminal cokernel of `W` is nonzero. Assume:

- `hsep`: every nonzero `H`-equivariant map from the terminal cokernel of `W` to that of
  `W'` gives a nonzero `H`-equivariant map `W → W'`;
- `hsep'`: every nonzero map `f` between the same terminal cokernels with
  \(f\circ\rho(g) = \rho'(\varepsilon g\varepsilon)\circ f\) gives a nonzero map
  `φ : W → W'` with the same property.

If the terminal cokernels of `A` and `B` in degree `k` are isomorphic under `X` via `e`,
then `extension A E` is isomorphic to `extension B E'` or to its twist by `χ`.

Proof. Let `p` be the retraction of `exists_retraction` for `j`, and `p'` the one for
`j'`, with terminal map `Q'`. The composite \(\psi = e\circ J\) is a nonzero `H`-map,
because \(QJ = 1\) and `e` is injective. Fix `y₀` with \(\psi y_0 \ne 0\). By the
detection property for `B`, either \(Q'\psi y_0 \ne 0\) or \(Q' T'\psi y_0 \ne 0\), where
`T'` is the terminal twist of `E'`.

- In the first case, \(Q'\circ\psi\) is a nonzero `H`-map, and `hsep` gives a nonzero
  `H`-map `φ : W → W'`. Then \(j'\circ\varphi\circ p\) is a nonzero `H`-map from `A` to
  `B`: it sends \(j(w)\) to \(j'(\varphi w)\), and `j'` is injective.
- In the second case, \(Q'\circ T'\circ\psi\) is nonzero and semilinear along the
  conjugation, since `T'` is (`terminalTwist_representation`). So `hsep'` gives a
  semilinear `φ`, and \(E'\circ j'\circ\varphi\circ p\) is a nonzero `H`-map from `A` to `B`.

In both cases, `IndexTwo.equiv_or_equiv_twist` concludes.

## Separation

`terminalExtension_separation`: assume in addition that the terminal cokernel of `W'` in
degree `k` is irreducible (`hsimple'`) and that the terminal cokernel of `B` is admissible
(`hadmT`). Then an `X`-isomorphism of terminal cokernels gives an isomorphism
`extension A E ≅ extension B E'`.

Proof. By `terminalExtension_equiv_or`, it remains to treat an isomorphism
`u : extension A E ≅ χ ⊗ extension B E'`.

- If `j'` is not onto, the column of `j'` is bijective and `IndexTwo.twistEquiv` gives
  `extension B E' ≅ χ ⊗ extension B E'`. Composing it with `u` gives the claim.
- If `j'` is onto, `terminalExtension_comp_isIrreducible` shows that the terminal cokernel
  of `B` is irreducible under `H`: the terminal map of the bijection `j'` is bijective,
  with inverse the terminal map of its inverse. `terminalExtension_twist_equiv` turns `u`
  and `e` into an isomorphism between the terminal cokernel of `B` and its twist by `χ`.
  `IndexTwo.not_equiv_twist` excludes this for a representation of `X` that is
  irreducible and admissible under `H`.

`terminalExtension_twist_equiv` takes the terminal map of `u`, which is a morphism of
representations of `H` with \(u\circ E = -E'\circ u\), and composes it with \(e^{-1}\). The
result commutes with `H`. Naturality of the terminal twist (`terminalMap_terminalTwist`)
and `terminalTwist_neg` show that it carries the action of `ε` to minus the action of `ε`.
So it intertwines the terminal cokernel of `B` with its twist by `χ`
(`IndexTwo.map_of_epsilon`).

## Use

`W` and `W'` are irreducible constituents of the restrictions to `H`, and `k` is the
terminal degree of their cuspidal support. The connected Aubert involution is a bijection
on irreducible representations, so `hsep` follows. `hsep'` follows in the same way after
transport along the conjugation (`conjugateTerminalEquiv` in
[IndexTwoTransport](IndexTwoTransport.md)). `hsimple'` is the connected irreducibility
theorem.
