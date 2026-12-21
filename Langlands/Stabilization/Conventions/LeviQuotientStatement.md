# Statement: Arthur's determinants on subspaces against Mœglin–Waldspurger's on quotients

Module `Langlands.Stabilization.Conventions.LeviQuotientStatement`, over the definitions of
`Langlands.Stabilization.Conventions.LeviDeterminant` and
`Langlands.Stabilization.Conventions.LeviQuotient`, and the quotient determinant
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.quotientDet` (`quotientDet W e he` is the
determinant of the map induced by `e` on `V/W`). This file states the comparison and does not
prove it.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, pp. 124–126 (the coefficient
`|det(w − 1)_{a_M^G}|⁻¹` of the twisted discrete part (3.1.1), and the spaces `a_G`, `a_M^G`);
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, 2016
(`moeglin-waldspurger-2016-twisted-stabilization-2`), X.5.1, pp. 1205–1206 (the coefficient
`|det(u − 1)|_{𝔞_M/𝔞_G}|⁻¹` and the scalar `|det(1 − θ)|_{𝔞_G/𝔞_{G̃}}|⁻¹`), and VI.6.2,
p. 706 (the notation `j(G̃) = |det(1 − θ)|_{𝔞_G/𝔞_{G̃}}|`).

## The statement

`ArthurMWDeterminantStatement`: for every finite-dimensional real vector space `V`, every
`S : TwistedLeviSpaces V` and every linear map `w` of `V` with `S.IsWeylAction w`, if
`a_{G⁰} = S.center` is the direct sum of the image and the kernel of `Ad(θ) − 1`, then:

1. `IsCompl S.arthurRelative S.fixedSpace`, that is, `a_M = a_M^G ⊕ a_G`;
2. `w − 1` maps `a_G = S.fixedSpace` into itself;
3. `w − 1` maps `a_{G⁰} = S.center` into itself;
4. for all invariance proofs `h₁`, `h₂`, `h₃`, `hF`, `hC`, `hK`:
   - `det(w − 1)_{a_M^G} = det(w − 1 | a_M/a_G)`;
   - `det(w − 1)_{a_M^{G⁰}} = det(w − 1 | a_M/a_{G⁰})`;
   - `det(Ad(θ) − 1)` on its image in `a_{G⁰}` equals `det(Ad(θ) − 1 | a_{G⁰}/a_G)`, the
     latter computed inside `a_{G⁰}` with `a_G` read as the kernel of `Ad(θ) − 1`.

The left sides are determinants of restrictions (`LinearMap.restrict`), the right sides are
`quotientDet`. The statement quantifies over the invariance proofs; by proof irrelevance the
restricted and induced maps do not depend on them.

The hypothesis on `Ad(θ) − 1` holds when `Ad(θ)` acts semisimply on `a_{G⁰}`, in particular
when it has finite order. Mœglin–Waldspurger assume that `θ*` has finite order (vol. 1,
`moeglin-waldspurger-2016-twisted-stabilization-1`, I.1.5, p. 8), and `θ` acts on the centre
of `G` as `θ*` does. Without the hypothesis `a_M^G` and `a_G` can intersect: if `Ad(θ) − 1` is
a nonzero nilpotent map, its image meets its kernel.

## Meaning for the two conventions

Mœglin–Waldspurger's `G` is Arthur's `G⁰`, so their `𝔞_G` is Arthur's `a_{G⁰}` and their
`𝔞_{G̃}` is Arthur's `a_G` (see `LeviQuotient.md`). Arthur takes `det(w − 1)` on the subspace
`a_M^G` of `a_M`. Mœglin–Waldspurger take `det(u − 1)` on the quotient `𝔞_M/𝔞_G` and divide by
`j(G̃)`. The second identity in 4 turns their quotient `𝔞_M/𝔞_G` into the subspace
`a_M^{G⁰}`, and the third turns `j(G̃)` into the absolute determinant of `Ad(θ) − 1` on the
subspace `a_{G⁰}^G`; `|det(1 − θ)| = |det(θ − 1)|` on any space. Together with
`ArthurKSDeterminantStatement` (module
`Langlands.Stabilization.Conventions.LeviDeterminantStatement`), which splits
`det(w − 1)_{a_M^G}` as `det(w − 1)_{a_M^{G⁰}} · det(Ad(θ) − 1)_{a_{G⁰}^G}`, this gives

`|det(w − 1)_{a_M^G}| = |det(w − 1 | 𝔞_M/𝔞_G)| · j(G̃)`

for the `w` of the statement. Arthur's coefficient `|det(w − 1)_{a_M^G}|⁻¹` is thus
Mœglin–Waldspurger's `|det(u − 1)|_{𝔞_M/𝔞_G}|⁻¹` times their scalar `j(G̃)⁻¹`. The first
identity in 4 states the same comparison directly with the quotient `a_M/a_G`. On the
quotient side, the Library's `quotientDet_mul` (module
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight`) splits `det(u − 1 | 𝔞_M/𝔞_{G̃})`
along `𝔞_{G̃} ≤ 𝔞_G ≤ 𝔞_M`.

The statement concerns only the determinants. It does not relate Arthur's elements
`w ∈ W(M)` to Mœglin–Waldspurger's elements `u ∈ G̃(F)` normalizing `M`. It also does not
relate the weights `|W_0^M| |W_0^G|⁻¹` and `w(M)⁻¹`; for the latter see `sum_semistandard_weight`
in the same `Weight` module. It makes no claim that the determinants are nonzero.
