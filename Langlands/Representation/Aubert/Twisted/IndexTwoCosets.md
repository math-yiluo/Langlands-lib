# Characters of an index-two extension on the two cosets

Let `H` be an open subgroup of index two in a locally compact, totally disconnected
Hausdorff group `X`, with a chosen involution `ε ∉ H` (an `IndexTwo H`). This file
computes characters of representations of `X` on each of the two cosets of `H` in terms
of `H`. It then applies the computation to the terminal cokernel of the
induction–Jacquet complex, with the action of `X` from [Extension](Extension.md). The
results are the inner and outer character formulas of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504), Appendix B, §B.5, for \(\tilde G = G\rtimes\langle\theta\rangle\) with
`H = G` and `ε = θ`. The tool is the coset restriction theorem
`Langlands.Endoscopy.Tempered.cosetRestriction`. The measure `ν` on `H` is the restriction
`μ.comap Subtype.val` of a Haar measure `μ` on `X`.

## Congruence

- `twistedDistribution_congr` and `character_congr`: twisted distributions and characters
  of equal representations agree, whatever admissibility proofs are used.

## Quotient character

`D.character : X →* ℂˣ` is the character with kernel `H`.

- `twist_comp_subtype`: on `H`, the twist of `σ` by `D.character ^ n` is `σ`.
- `twist_epsilon`: the twist of `σ` by `D.character ^ n` sends `ε` to \((-1)^n\,\sigma(\varepsilon)\).

## Restricting tests

- `innerRestriction hH f` is the restriction of a test function `f` on `X` to `H`.
- `outerRestriction hH D f` is the test function \(g\mapsto f(\varepsilon g)\) on `H`
  (`outerRestriction_apply`). It is the restriction to `H` of the left translate of `f`
  by \(\varepsilon^{-1}\).
- `cosetTest_innerRestriction`: a test vanishing off `H` is the extension by zero of its
  restriction (`cosetTest H hH 1`).
- `cosetTest_outerRestriction`: a test vanishing on `H` is the translate by `ε` of the
  extension by zero of its outer restriction (`cosetTest H hH ε`).

## Characters on the cosets

Let `σ` be a representation of `X` that is admissible, with admissible restriction to `H`.

- `character_of_vanish_off`: for `f` vanishing off `H`,
  \(\Theta^X_\sigma(f)=\Theta^H_{\sigma|_H}(f|_H)\).
- `character_of_vanish_on`: for `f` vanishing on `H`,
  \(\Theta^X_\sigma(f)=\mathrm{tw}^H_{\sigma|_H}(\sigma(\varepsilon))(\varphi)\) with
  \(\varphi = \) `outerRestriction hH D f`. Here \(\mathrm{tw}\) is the twisted distribution
  `twistedDistribution`.
- `character_twist_of_vanish_off`: twisting `σ` by a power of `D.character` leaves the
  character unchanged on tests vanishing off `H`.
- `character_twist_of_vanish_on`: twisting by `D.character ^ n` multiplies the character by
  \((-1)^n\) on tests vanishing on `H`.

## The terminal cokernel

The section `Terminal` has the data of [Extension](Extension.md): a family of
semidirect decompositions of `H` indexed by a finite linearly ordered type `ι : Type uI`, a
twist `F` of the family whose automorphism is conjugation by `ε` and whose permutation
`F.a` is an involution, and a smooth representation `A` of `H` with an involution `E`
semilinear along `F.θ`. `terminalExtension … m` is the representation of `X` on the
terminal cokernel in degree `m`, with `ε` acting by `terminalTwist`.

- `terminalExtension_comp_subtype`: its restriction to `H` is the terminal representation
  of `H`.

Both formulas assume that every degree is admissible, that the complex is exact in every
degree `k < m`, that the terms `Term s` with `|s| > m` are zero, and that the terminal
cokernel is admissible under `H` and under `X`.

- `terminalExtension_inner`: for `f` vanishing off `H`,
  \(\sum_s(-1)^{|s|}\,\Theta^H_{\mathrm{Term}(s)}(f|_H) = (-1)^m\,\Theta^X_{\mathrm{Terminal}_m}(f)\).
  This is `inner_identity` of [IndexTwoCharacter](IndexTwoCharacter.md) combined with
  `character_of_vanish_off`.
- `terminalExtension_outer`: for `f` vanishing on `H`,
  \(\sum_{s\,:\,F.a(s)=s}(-1)^{\mathrm{orbitCount}(F.a,s)}\,\mathrm{naturalTrace}(s)(\varphi)
  =(-1)^m\,\Theta^X_{\mathrm{Terminal}_m}(f)\) with \(\varphi=\) `outerRestriction hH D f`.
  This is `outer_identity` combined with `character_of_vanish_on`, since `ε` acts on the
  terminal cokernel by `terminalTwist` (`terminalExtension_epsilon`).
