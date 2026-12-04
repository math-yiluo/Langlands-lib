# Character parts of induction with compact coset space

Let `G` be a topological group, `P` a subgroup, `σ` a representation of `P` on a
complex vector space, and `ι : A →* P` a homomorphism whose image is central in
`G` (hypothesis `hι`). For a character `χ` of `A`, `characterSpace π χ d` is the
space of vectors killed by `(π a - χ a)^d` for every `a`, and `characterPart π j χ`
the union of these spaces over `d`, the generalized `χ`-part along `j`. This module
computes these parts for the smooth induced representation
`smoothInduced P σ`, along the composite `P.subtype.comp ι`.

Let `(H, N)` be a special pair in `G` and `χ` a genuine character of
`N ∩ Z(G)`, as in Kaplan, Lapid, and Zou, Proposition 3.10. For `π` in `M_χ(G)`
they decompose `π|_H` into copies of Lagrangian restrictions indexed by the
characters `ψ′` of `N ∩ H` compatible with `χ` (Proposition 3.10(3), p. 1051, with
its proof on pp. 1052–1053). Each summand is locally-`ψ′` on `N ∩ H` in the sense of
their Section 2 (p. 1044): for every vector `v` of the summand there is an integer
`m ≥ 0`, depending on `v`, such that `(π(x) - ψ′(x))^m v = 0` for every
`x ∈ N ∩ H`; in particular `N ∩ H` need not act by scalars. The proof of
Proposition 5.1 (p. 1068) uses Lagrangian restriction together with normalized parabolic induction. The
statements here describe generalized character parts of an induced
representation by its values. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `mem_smoothInduced_characterSpace_iff`: an induced function lies in
  `characterSpace` for the exponent `d` exactly when all of its values lie in the
  corresponding `characterSpace` of `σ.comp ι` for the same `d`. Evaluation at `x`
  intertwines the two actions of `A` (`centralEvaluation`, which uses the
  centrality of `ι`), so it commutes with the `d`-th powers of the test operators.
- `centralCoefficientAction P σ ι hι p`: for `p ∈ P`, the operator `σ p` as an
  intertwining map of `σ.comp ι` to itself, again by centrality.
- `mem_smoothInduced_characterPart_iff`: when `P \ G` is compact, an induced
  function lies in the generalized `χ`-part exactly when each of its values lies in
  the generalized `χ`-part of `σ` along `ι`. For the converse direction a
  fixed open subgroup `K` stabilizes the function, finitely many double cosets
  `P i K` cover `G` (`exists_finset_doubleCoset_cover`), and the largest exponent
  at the representatives works everywhere: the value at `p i k` is `σ p` applied to
  the value at `i`, and `centralCoefficientAction` preserves the character spaces.
