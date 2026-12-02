# Coefficient equivariance of the vector point-to-tangent comparison

Let `L/k` be a field extension. Let `V` be an affine group scheme over `k`
with natural vector coordinates `e` over `k`, that is, an identification of
its points on every test scheme with `n`-tuples of global functions,
compatible with pullback (`IsNaturalVectorCoordinates`).

## The comparison in descended coordinates

`baseChangedVectorPointLieEquiv k L e he` maps the rational points of the base
change of `V` to `L` onto the Lie algebra of that base change, its
dual-number Lie kernel `lieKernel (baseChanged k L V) L`. It is a
multiplicative equivalence onto the additive group of that kernel. It is the
composite of three maps:

- the pullback comparison `baseChangeCoeffEquiv`, from rational points of the
  base change to the `L`-valued points of `V`;
- the point-to-tangent map `vectorPointLieEquiv`, which sends an `L`-point to
  the tangent vector with the same coordinates in `e`;
- the inverse of the Lie pullback comparison `Lie.kernelBaseChangeLinearEquiv`.

For `σ ∈ Aut_k(L)`, `baseChangedVectorPointLieEquiv_rationalConjugate` shows
that this map intertwines two coefficient actions. On points the action is
`rationalConjugate k L V σ`. On Lie vectors it is the semilinear map
`Lie.baseChangeGaloisEquiv k L V σ`. Under the pullback comparisons both
actions are the coefficient maps of `V` induced by `σ`
(`baseChangeCoeffEquiv_rationalConjugate` and `Lie.baseChangeGaloisEquiv_apply`).
The point-to-tangent map commutes with every coefficient map
(`vectorPointLieEquiv_naturality`).

## Existence for groups of exponent `p`

`exists_galoisEquivariantPointLieEquiv_of_residuePower` takes a perfect field
`k` of characteristic `p` and an algebraically closed extension `L`. Let `V`
be a smooth connected commutative affine group over `k`, and suppose
`x ^ p = 1` for every rational point `x` of the base change of `V` to `L`.
Then the theorem gives a multiplicative equivalence from these points to the
additive group of the Lie algebra of the base change. It intertwines
`rationalConjugate k L V σ` with `Lie.baseChangeGaloisEquiv k L V σ` for
every `σ ∈ Aut_k(L)`.

The proof has three steps.

1. The base change of `V` is smooth over the algebraically closed field `L`,
   hence reduced. Maps out of it to a separated scheme are determined by
   rational points (`hom_ext_rationalPoints`). So the `p`th power of its
   identity map is the constant map `1`.
2. Pullback along `Spec L ⟶ Spec k` is faithful, because the field extension
   is an fpqc cover. So the same equation holds for the identity of `V`, and
   hence `x ^ p = 1` for every point `x` of `V` with values in any scheme
   over `k`.
3. The vector group theorem `perfectFieldExponentVectorGroup` (Milne,
   *Algebraic Groups* (2017), Proposition 14.54, printed p. 297) then gives
   an isomorphism of `V` with a vector group over `k`, and so natural vector
   coordinates over `k`. The equivalence is `baseChangedVectorPointLieEquiv`
   for these coordinates. It depends on the chosen coordinates.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.10.17 (printed p. 695), state for a torus and `0 < r < s ≤ r + 1` an
isomorphism between the depth-`r` to depth-`s` quotients of its points and of
its Lie algebra, compatible with unramified extensions. Their argument applies
to the cokernel of a special-fibre homomorphism a non-canonical
`Gal(f̄/f)`-equivariant isomorphism `A(f̄) → Lie(A)(f̄)`, for a vector group
`A` over the residue field `f`. They obtain it by choosing an isomorphism
`A ≅ G_a^n` over `f`. The comparison here is that isomorphism, for an
arbitrary field extension `L/k` and its automorphism group `Aut_k(L)`.

The argument takes the vector-group structure of the cokernel from
Proposition B.10.12 (printed p. 691). That proposition and the printed range
of B.10.17 fail for wildly ramified tori. For the torus induced from
`Q₂(i)/Q₂`, with `r = 1/2` and `s = 3/2`, the point quotient has an element of
order 4, while the Lie quotient is killed by 2. The statement holds uniformly
for `0 < r < s ≤ min(r + 1, 2r)`; see section 4 of the page of
`Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements`. The
existence theorem here therefore takes the exponent equation `x ^ p = 1`, for
the residue characteristic `p`, as a hypothesis. It derives the vector-group
structure from that equation by Milne's Proposition 14.54, and not from
Proposition B.10.12.
