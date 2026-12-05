# Subquotients of unramified principal series under extension of the coefficient field

Module `Langlands.Shimura.Unitary.PrincipalSeriesScalarExtension`, namespace
`Langlands.Shimura.KottwitzUnramified`.

## Contents

`KottwitzUnramified.IsSubquotientOf ρ τ` (`Langlands.Shimura.Unitary.KottwitzPrincipalSeries`)
says that some subrepresentation of `ρ` maps onto `τ` by an intertwining map. The module proves:

* `IsSubquotientOf.trans`: a subquotient of a subquotient is a subquotient. If `S₁ ⊆ ρ` maps onto
  `π` by `f₁` and `S₂ ⊆ π` maps onto `τ` by `f₂`, then `f₁⁻¹(S₂) ⊆ S₁` is a subrepresentation of
  `ρ` and `f₂ ∘ f₁` maps it onto `τ`.
* `IsSubquotientOf.comp`: subquotients are preserved by restriction along a group
  homomorphism `φ : H → G`.
* `IsSubquotientOf.of_equiv`: the quotient may be replaced by an equivalent representation.
* `IsSubquotientOf.refl`: every representation is a subquotient of itself.
* `liftBaseChange_compLeft_injective`: for a field extension `Ω'/Ω` and a set `X`, the map
  `Ω' ⊗_Ω (X → Ω) → (X → Ω')`, `a ⊗ f ↦ a · f`, is injective. Proof: write an element as
  `∑ b_i ⊗ m_i` over a basis `(b_i)` of `Ω'` over `Ω`; if `∑ m_i(x) b_i = 0` for every `x`, linear
  independence of the `b_i` gives `m_i(x) = 0`.
* `IsSubquotientOf.smoothInduced_scalarExtension`: let `P` be a subgroup of a topological group
  `G`, `σ` a one-dimensional representation of `P` over `Ω` on `Ω`, `σ'` one over `Ω'` on `Ω'`
  with `σ'(q)(x) = σ(q)(x)` for `x ∈ Ω ⊆ Ω'`, and `ρ` a representation of `G` over a field `L`
  with `L → Ω → Ω'` a tower. If the scalar extension `Ω ⊗_L ρ` is a subquotient of the smooth
  induction `Ind_P^G(σ)` (`Langlands.Induction.smoothInduced`), then `Ω' ⊗_L ρ` is a subquotient
  of `Ind_P^G(σ')`.
* `UnramifiedChart.isSubquotientOf_principalSeries_scalarExtension`: the case of the unramified
  principal series `c.principalSeries ξ` of `G(ℚ_p)` (induction from the Borel subgroup of the
  line `c.borelLine ξ`): if `Ω ⊗_L ρ` is a subquotient of `Ind_B^G(ξ)` over `Ω`, then `Ω' ⊗_L ρ`
  is a subquotient of `Ind_B^G(ξ')` over `Ω'`, where `ξ'` is `ξ` followed by `Ω → Ω'`.

## Proof of the extension statement

Pushing values along `Ω → Ω'` maps a smooth induced function `f` for `σ` to one for `σ'`
(`inducedScalarMap`): covariance follows from the compatibility of `σ` and `σ'`, and an open
subgroup fixing `f` also fixes its image. This map is `Ω`-linear and commutes with right
translation. Let `S ⊆ Ind_P^G(σ)` map onto `Ω ⊗_L ρ` by `f`. Its `Ω'`-linear extension
`Φ : Ω' ⊗_Ω S → Ind_P^G(σ')` is injective: followed by evaluation of functions it equals
`Ω' ⊗_Ω (G → Ω) → (G → Ω')` after `Ω' ⊗_Ω S → Ω' ⊗_Ω (G → Ω)`, which is injective because
`Ω'` is flat over the field `Ω`, and the first map is injective by
`liftBaseChange_compLeft_injective`. `Φ` is `G`-equivariant, so its range `S'` is a
subrepresentation of `Ind_P^G(σ')` isomorphic to `Ω' ⊗_Ω S`. The map
`Ω' ⊗_Ω S → Ω' ⊗_Ω (Ω ⊗_L V) ≅ Ω' ⊗_L V` (extension of `f`, then cancellation of the base
change) is surjective because `f` is, and `G`-equivariant on pure tensors; transported to `S'`
it exhibits `Ω' ⊗_L ρ` as a subquotient of `Ind_P^G(σ')`.

For the principal series the compatibility is `ξ'(b) x = ξ(b) x` in `Ω'` for `x ∈ Ω`, since
`c.borelLine ξ` acts on the line by multiplication with `ξ` of the torus part.

## Use

Kottwitz's principal-series parameters (`UnramifiedChart.HasPrincipalSeriesParameter`) are
characters with values in an extension `Ω` of the field of definition, typically an algebraic
closure. The extension statement passes from such a parameter to its image under an embedding
`Ω → ℂ`, where the unramified matching between the similitude and unitary groups is stated.
