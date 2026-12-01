# Positive-depth quotients of `GL_N` at special and chamber points

Module `Langlands.Geometry.Building.PositiveDepth.GeneralLinearStatement`, at an arbitrary
universe `u`. It states `GeneralLinearPositiveDepthStatement` and does not prove it.

## Objects

`F` is a nonarchimedean local field of either characteristic with valuation ring `𝒪`, maximal
ideal `𝔪` and residue field `𝔣 = 𝓀[F]` of order `q`. `G = GeneralLinear.groupScheme (Fin N) F` is
`GL_N` over `F`, and `P : ParahoricBuildingData G` is arbitrary parahoric-building data satisfying
the apartment axioms; such data exist (`valuationApartmentAxiomsExistence` with
`ParahoricBuildingData.exists_toValuationBuildingData_eq`). `Ψ = P.affineRoots` is the set of
affine roots of KP Definition 6.3.4, affine functions on the apartment `P.Apartment`; `ψ(x)` is the
value at the point `x`. `P_{x,r}` and `P_{x,r+}` are `P.positiveDepthGroup x r` and
`P.positiveDepthGroupPlus x r` of [`Definitions`](Definitions.md). The quotients `P_{x,r}/P_{x,s}`
are coset types, so their cardinality is the index. `#S` is `Set.ncard S`, and `⌈·⌉₊` the natural
ceiling.

A special point is `AffineRootSystem.IsSpecialPoint Ψ x` (KP Definition 1.3.39 (1)): every affine
root hyperplane is parallel to one through `x`. A point of a chamber is a point at which no affine
root vanishes (`AffineRootSystem.IsChamber`).

## The statement

For every `N` and every such `P`:

1. for every point `x` and `0 < r ≤ s`, `P_{x,r}/P_{x,s}` has
   `q^(N (⌈s⌉ - ⌈r⌉) + #{ψ ∈ Ψ | r ≤ ψ(x) < s})` elements;
2. for every point `x` and every positive integer `n`, `P_{x,n}/P_{x,n+}` has
   `q^(N + #{ψ ∈ Ψ | ψ(x) = n})` elements;
3. for every point `x` and every `r > 0` that is not an integer, `P_{x,r}/P_{x,r+}` has
   `q^(#{ψ ∈ Ψ | ψ(x) = r})` elements;
4. at a special point `x`, `P_{x,n}/P_{x,n+}` has `q^(N²)` elements for every positive integer `n`,
   and `P_{x,r}/P_{x,r+}` has one element for every `r > 0` that is not an integer;
5. at a point `x` of a chamber, `P_{x,n}/P_{x,n+}` has `q^N` elements for every positive integer
   `n`.

For `N ≥ 2`, `GL_N` has relative roots, and items 4 and 5 give `q^(N²)` and `q^N` elements for
`P_{x,1}/P_{x,1+}` at a special point and at a point of a chamber: the quotients depend on the
point. Item 3 at a point of a chamber is nontrivial at the non-integral values of the affine
roots, where the quotients at a special point are trivial.

## Mathematical content

The maximal split torus `S` of `P` is a maximal torus of `GL_N`, its centralizer is `Z = S ≅ Gₘ^N`,
and the relative roots are the `N(N-1)` roots of type `A_{N-1}`, each with root group `𝔾_a`.

- *Torus part.* `S` is split, so its minimal congruent filtration is the standard one (KP
  Corollary B.10.13) and `Z(F)_r = (1 + 𝔪^⌈r⌉)^N` for `r > 0`, with the valuation normalized by
  `ord_F`. Hence `Z(F)_r/Z(F)_s` has `q^(N(⌈s⌉ - ⌈r⌉))` elements.
- *Root part.* By axiom V 6 (`isOmegaCompatible`), a valuation `x` of the root datum satisfies
  `x_a(u_a(t)) = ord_F(t) + c_a(x)` for a root `a` and a pinning `u_a : 𝔾_a ≅ U_a`. The affine roots
  with derivative `a` are therefore the functions `ψ` with `ψ(x) ∈ c_a(x) + ℤ`, one for each
  value, and `U_{a,x,r}/U_{a,x,s} ≅ 𝔪^⌈r - c_a(x)⌉ / 𝔪^⌈s - c_a(x)⌉` has `q^(#{ψ ∈ Ψ_a | r ≤ ψ(x) < s})`
  elements.
- *Product.* For `r > 0`, `P_{x,r}` is the product `U⁻_{x,r} Z(F)_r U⁺_{x,r}` of its intersections
  with the two opposite unipotent radicals and with `Z(F)` (KP Proposition 7.3.12 for the
  constant concave function `r > 0`, with part (6) added in the corrections), and likewise for
  `P_{x,s}`, so the index of `P_{x,s}` in `P_{x,r}` is the product of the indices of the
  factors. This gives item 1.
- *Graded pieces.* `P_{x,r+} = P_{x,s}` for `s > r` close to `r`. Then `⌈s⌉ - ⌈r⌉` is `1` if `r` is an
  integer and `0` otherwise, and `#{ψ | r ≤ ψ(x) < s} = #{ψ | ψ(x) = r}`, which gives items 2 and 3.
- *Special points.* At a special point, every root `a` has an affine root with derivative `±a`
  vanishing at `x`; since `Ψ = -Ψ`, the values of `Ψ_a` at `x` are exactly the integers. So each of
  the `N(N-1)` roots contributes one affine root of value `n`, giving `N + N(N-1) = N²`, and none
  of non-integral value.
- *Chamber points.* `Ψ_a + ℤ = Ψ_a`, so an affine root with an integral value `n` at `x` gives the
  affine root `ψ - n` vanishing at `x`. At a point of a chamber there is none, and only the torus
  contributes at integral depths.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 1.3.39 (special
points), Definition 6.3.4 (affine roots), Proposition 7.3.12 (product decompositions),
Definition 13.2.1 (the groups `P_{x,r}`), §13.5 (printed p. 474, PDF p. 505: the minimal
congruent filtration of tori), and Corollary B.10.13 (printed p. 692, PDF p. 723). The
corrections of 1 November 2024 (`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`) add part (6) to Proposition
7.3.12 (PDF p. 33): for `f(0) > 0` the product map over an arbitrary ordering of the roots is an
isomorphism. They have no entry for the other items cited here.
