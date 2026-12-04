# An apartment containing a pointwise-fixed split torus

`IsFixedPointRepresentation.comp_aut_eq` records that a fixed-point
representation `c : C ⟶ H` of an action `θ` is unchanged by composing with
every automorphism `θ t`.

## Setting

Both apartment theorems below work over the maximal unramified extension.
`F` is a nonarchimedean local field and `K = F^ur` is the actual field
`inertiaFixedField F`. `H` is an affine group scheme over `K`, and
`B : MaximalUnramified.BuildingData F H` is building data for `H` over `K`
with the integer-valued valuation `MaximalUnramified.valuation F`; these data
supply the connected reductivity of `H` and the chart torus `B.S`, a maximal
split torus of `H`. `S` is a commutative group scheme over `K`, and both
theorems take `S` to be a split torus with a closed-subgroup embedding
`i : S → H` (`IsSplitSubtorus i`).
The subgroup `S(K)^1 = characterValuationKernel (valuation F) S.toGrp`
consists of the rational points on which every character has valuation zero;
because `S` is a split torus, this is its bounded subgroup (for
`S = 𝔾ₘ^r` it is `(R^×)^r`). The integer
ring `R = fixedFieldIntegers F` of `K` is a Henselian discrete valuation
ring whose residue field is algebraically closed, being an algebraic closure
of the residue field of `F`.

The residue-field condition matters. Over `ℚ₂`, the bounded diagonal points of
`PGL₂` have representatives `diag(u, 1)` with `u ∈ ℤ₂ˣ`. They act trivially
on `L/2L` for `L = ℤ₂²`, so they fix the neighboring vertex of the standard vertex
given by the line spanned by `(1, 1)` modulo 2. That vertex lies outside the
diagonal apartment, which is the only apartment of a maximal split torus
containing the diagonal torus.

## A torus fixing a point

`exists_translatedApartment_of_unitFixed_splitTorus` starts from a split
subtorus `i : S → H` whose bounded points `S(K)^1` fix a building point `x`. It
produces a rational point `g`, a torus map `f : S ⟶ B.S` and an apartment
point `a` with `f ≫ B.i ≫ Int(g) = i` and `g · a = x`. The proof writes
`x = g₀ · a` and constructs the integral model whose full integral points are
the intersection of the character-valuation kernel
`H(K)^1 = characterValuationKernel (valuation F) H` and the pointwise fixer of
`a` (Kaletha–Prasad, §12.1). The subgroup `H(K)^1` alone is in general not
bounded: for `H = SL₂` it is all of `SL₂(K)`.
The conjugated torus `i ≫ Int(g₀⁻¹)` has its bounded points in this fixer.
Its closure in the integral model is a split torus, which factors through the
neutral model. Henselian lifting over `R`
(`HenselianTorusLifting.containingMaximalData`, applied with the residue
field of `R`) supplies a containing integral torus whose residue fibre is a
maximal split torus. Since `R` is Henselian with algebraically closed, hence
separably closed, residue field, this integral torus is split
(`RelativeTorus.IsTorus.isSplitTorus_of_isSepClosed`). Integral conjugacy
(`exists_integralPoint_conjugacy_of_bounded_residueMaximal`) moves its
generic fibre onto the chart torus `B.S` by a neutral integral point, which
fixes `a`. The actual map from `S` is retained throughout.

## A torus fixed by a finite group

`exists_thetaFixedPoint_translatedApartment_of_splitTorus` adds a finite
group `Θ` acting on `H` by `θ` and on the reduced building by a chart action
`ρ`, with `i` fixed by every `θ t`. It returns the same data with `g · a`
fixed by every `ρ t`. The proof first extends `i` to a maximal split torus and
conjugates it to the chart torus. The bounded points of `S` then fix every
point of one translated apartment. Equivariance makes them fix the finite
`ρ`-orbit of such a point. The invariant metric of
`exists_thetaFixedPoint_of_finite_invariant` supplies a point fixed by `Θ`
and by every element preserving the orbit. The first theorem then applies at
this point.

This construction supplies a starting apartment for the fixed-facet argument
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §12.3.1(2),
pp. 443–444.
