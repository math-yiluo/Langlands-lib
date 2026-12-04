# Dense open regular twists on a represented Levi

Waldspurger V.1.1 uses regular unitary twists, meaning that no element of the ambient Levi normalizer outside the Levi fixes the twisted isomorphism class. `exists_denseOpenRegularTwists` gives one open parameter set on which this holds.

## Statement

The setting is a group scheme `G` over a nonarchimedean local field `F` whose rational points form a nonarchimedean topological group, an affine group scheme `M`, and morphisms `p : P → G`, `l : M → P` and `a : A → M` with a parabolic root presentation: `p` is a parabolic subgroup with rational Levi `l`, `a` is a split component of `M`, and a maximal split torus, a generic cocharacter and a set of simple relative roots identify `p` and `l` with a standard parabolic and its standard Levi. The theorem takes `G` connected reductive, a nontrivial smooth complex representation `π` of the rational Levi point subgroup (the image of the rational points of `M` in `G(F)`), and a character `ω` of the centre of that subgroup that is a central character of `π`.

It gives a set `O` of unramified characters of `M(F)` (for the rational norm characters of `M`) that is open, dense, and dense after restriction to unitary characters, such that for every unitary unramified character `χ` of `M(F)` lying in `O`, the twist of `π` by the corresponding unramified character of the Levi point subgroup is normalizer regular: no element of the normalizer of the Levi point subgroup outside it carries the twist to an equivalent representation.

## Proof

The proof uses the central-character tests of regular unitary twist existence. Finitely many representatives of the normalizer modulo the Levi are chosen; each representative outside the Levi moves the rational norm of some central point of `M(F)`. If such a representative preserved the class of the twist, the twisted central characters would agree at that point and its conjugate, which forces a regular function of the unramified parameter, formed from the corresponding character evaluations, to take a fixed scalar value. Its difference from that scalar is a nonzero regular function. Removing the finitely many zero sets gives an open subset dense in the full parameter group and after restriction to unitary parameters. The regularity concerns the actual literal Levi action, transported from the represented parameter group by the Levi point homeomorphism of the presentation.
