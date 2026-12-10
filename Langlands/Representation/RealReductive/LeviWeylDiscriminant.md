# The Lie algebra and the Weyl discriminant of `Z_G(A) = MA`

Let `P = MAN` be a parabolic pair of a linear real reductive group `R`. The Library has two real
reductive groups attached to it: `MA = P.leviGroup`, on `Z_G(A) = P.leviSubgroup`, and
`M = P.zeroLevi`, on `P.zeroLeviSubgroup`. Every `z ∈ MA` decomposes as `z = m exp H`, with
`H = P.splitCoord z ∈ 𝔞` and `m = P.zeroLeviPart z ∈ M` (module `ParabolicLanglands`). This
module compares the Lie algebras, adjoint actions and Weyl discriminants of the two groups. These
are the standard facts behind the normalisation `|D_{MA}(z)|^{1/2}` of the inducing character term
in Knapp (1986), §X.3, printed pp. 347–350; the proofs below are derived from the Library's
definitions.

## Lie algebras

- `mem_leviGroup_lieAlgebra`: the Lie algebra of `MA` is `P.leviLie`, the elements of the
  Lie algebra of `R` that commute with `𝔞`. `mem_leviGroup_lieAlgebra_of_mem_zeroLevi`: the Lie
  algebra of `M` is contained in it.
- `eq_zero_of_mem_splitPart_of_mem_zeroLevi`: `𝔞` meets the Lie algebra of `M` in `0`. If `H` lies
  in both, then `exp H` lies in `M`, so its `𝔞`-coordinate is both `H` and `0`.
- `splitCoord_leviExp_smul`: `H(exp tX) = t H(exp X)` for `X ∈ 𝔩`. The map `t ↦ H(exp tX)` is a
  continuous additive map `ℝ → 𝔞`, because `P.splitCoord` is a homomorphism (`splitCoord_mul`).
- `sub_splitCoord_mem_zeroLevi`: `X - H(exp X)` lies in the Lie algebra of `M`. Indeed
  `exp(t(X - H)) = exp(tX) exp(-tH)` is the `M`-component of `exp(tX)`.
- `isCompl_leviZeroLie_leviSplitLie`: inside the Lie algebra of `MA`, the subspaces
  `P.leviZeroLie` (the Lie algebra of `M`) and `P.leviSplitLie` (`𝔞`) are complementary.

## Adjoint actions and Weyl discriminants

- `leviGroup_adjoint_of_mem_leviSplitLie`: `Ad z` fixes `𝔞`. On the Lie algebra of `M`, `Ad z` is
  `Ad(P.zeroLeviPart z)` (`coe_leviGroup_adjoint_of_mem_leviZeroLie`), because `exp H` commutes
  with `𝔩`.
- `charpoly_leviGroup_adjoint`: the characteristic polynomial of `Ad z` on the Lie algebra of `MA`
  is that of `Ad(P.zeroLeviPart z)` on the Lie algebra of `M`, times `(T - 1)^{dim 𝔞}`. The proof
  conjugates `Ad z` by `Submodule.prodEquivOfIsCompl` into a product map, which is block diagonal
  with blocks `Ad(P.zeroLeviPart z)` and the identity of `𝔞` (`LinearMap.charpoly_prodMap`).
- `leviGroup_weylDiscriminantCoefficients`: the coefficients of `det((T + 1) I - Ad z)` for `MA`
  are those for `M` at `P.zeroLeviPart z`, shifted by `dim 𝔞`.
- `leviGroup_weylDiscriminant`: `D_{MA}(z) = D_M(P.zeroLeviPart z)`. The Weyl discriminant is the
  coefficient of `det((T + 1) I - Ad g)` at the least index where some element of the identity
  component makes it nonzero. `P.zeroLeviPart` maps the identity component of `MA` into that of
  `M`, and the inclusion maps the identity component of `M` into that of `MA`. So this index
  for `MA` is `dim 𝔞` plus the one for `M`.
- `leviGroup_isRegular_iff`: `z` is regular in `MA` exactly when `P.zeroLeviPart z` is regular in
  `M`.
- `zeroLeviPart_of_mem`: the `M`-component of an element of `M` is that element.

## The split component of `M`

`zeroLevi_lieSplitComponent_eq_bot`: the split Lie component of `M` is `0`. Let `X` be a
`†`-fixed central element of the Lie algebra of `M`. It commutes with `𝔞`, and with every
`Y ∈ 𝔩` because `Y = (Y - H(exp Y)) + H(exp Y)`. So `X ∈ 𝔞` by `ParabolicPair.mem_splitPart`,
and `X = 0` because `𝔞` meets the Lie algebra of `M` in `0`. With
`ParabolicPair.zeroLevi_zeroGroup_eq_top` (`⁰M = M`), this shows that the slice `⁰M` of `M` is
the full group with trivial split component.
