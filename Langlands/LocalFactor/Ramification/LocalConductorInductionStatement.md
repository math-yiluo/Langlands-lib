# Artin and Swan conductors of finite induction in positive characteristic

This module states the conductor formulas for an induced representation of a
finite Galois group of a local field of positive characteristic. The target is
`Langlands.Ramification.Local.PositiveCharFiniteConductorInductionStatement`, a
`def` returning `Prop`. This module states the result; it does not prove it.

## Fields and local structures

The statement quantifies over a prime `p` (`Fact p.Prime`) and a field `K` with
`CharP K p`, a valuative relation, a topology and `IsNonarchimedeanLocalField K`.
So `K` is a nonarchimedean local field of characteristic `p`.

It further quantifies over fields `E` and `L` with algebras `K → E`, `K → L`,
`E → L`, the compatibility `IsScalarTower K E L`, finite dimension of `E` and
of `L` over `K`, and `IsGalois K L`. Field homomorphisms are injective, so `E`
is an intermediate field of `L/K` up to isomorphism. The hypothesis
`FiniteDimensional K E` also follows from the tower. As a subextension of the
separable extension `L/K`, the extension `E/K` is separable. No Galois hypothesis
is made on `E/K`.

The realizations are `S : LocalField.TopologicalData K E` and
`T : LocalField.TopologicalData K L`. Each supplies a topology, a valuative
relation extending that of `K`, the `K`-module topology and a nonarchimedean
local field structure. The body installs the topology, valuative relation,
valuative extension and local-field structure of `S` as local instances. Then
`𝒪[K]` is the valuation ring of `K`, `S.Integers` is the valuation ring
`𝒪_E` of `E`, and `𝒪[K] → S.Integers` is the scoped algebra
`Langlands.ClassFieldTheory.Local.localIntegerAlgebra K E`, the restriction of
`K → E`. The ring `T.Integers` is the valuation ring `𝒪_L` of `L`.

No compatibility between `S` and `T` is assumed, and none is needed. Since `K`
is complete, the finite extension `E` has a unique valuation extending that
of `K` (Serre, II §2, Proposition 3, Corollary 2). The valuation of `T`
restricted along `E → L` is such an extension, so it is the valuation of `S`.

## Arithmetic of `E/K`

With the instances of `S`, the statement sets

- `e := Langlands.ClassFieldTheory.Local.localRamificationFactor K E`, the
  normalized order in `E` of the image of a uniformizer of `K`. The Library
  theorem
  `Langlands.ClassFieldTheory.Local.map_maximalIdeal_eq_localRamificationFactor`
  gives
  `𝔪_K 𝒪_E = 𝔪_E ^ e`, so `e` is the ramification index of `E/K`;
- `f := Langlands.ClassFieldTheory.Local.localResidueDegree K E`, the dimension
  of the residue field of `𝒪_E` over that of `𝒪[K]`, the residue degree.

The conclusion begins with `∃ δ : ℕ`. The first conjunct is
`differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ`: the different
`𝔇_{E/K}` of Mathlib's `differentIdeal`, for the actual integer algebra, is
`𝔪_E ^ δ`. In the discrete valuation ring `𝒪_E` the powers of `𝔪_E` are
pairwise distinct, so `δ` is the exponent `v_E(𝔇_{E/K})`. The two formulas
below use this same `δ`.

## Coinduction and conductors

Write `G = L ≃ₐ[K] L` and `H = L ≃ₐ[E] L`. The map
`φ = AlgEquiv.restrictScalarsHom K : H →* G` regards an `E`-automorphism as a
`K`-automorphism. It is injective (Mathlib's
`AlgEquiv.restrictScalarsHom_injective`), and its image is the subgroup of `G`
fixing `E`, of index `[E : K]`.

The coefficients are an arbitrary field `A` with `ringChar A ≠ p`. This includes
every field of characteristic zero and every finite field of characteristic
`ℓ ≠ p`. A representation `ρ` of `H` on an arbitrary finite-dimensional
`A`-vector space `V` is allowed; no irreducibility or positive dimension is
assumed. The universes `uK`, `uE`, `uL`, `uA` and `uV` of `K`, `E`, `L`, `A` and
`V` are independent.

The induced representation `ρ↑` is Mathlib's `Representation.coind φ ρ`. Its
space `coindV φ ρ` consists of the functions `F : G → V` with
`F (φ h * g) = ρ h (F g)`, and `g'` acts by `(g' · F) g = F (g * g')`. Since `φ`
is injective of finite index, this is the induced representation `Ind_H^G ρ`,
of dimension `[E : K] · dim_A V`.

`Langlands.Ramification.Local.artinConductor T K` and
`Langlands.Ramification.Local.swanConductor T K` are the rational sums of
`Langlands.LocalFactor.Ramification.LocalGalois` for `G` acting on `T.Integers`;
`artinConductor T E` and `swanConductor T E` are the same sums for `H` acting on
the same ring. For the lower ramification groups `G_i` of `G`,

`a_K(σ) = Σ_{i≥0} (|G_i| / |G_0|) · (dim σ − dim σ^{G_i})`,

and `sw_K(σ)` is the same sum over `i ≥ 1`. The sums `a_E` and `sw_E` use the
lower groups `H_i` of `H`.

## The statement

For every such `A`, `V` and `ρ`, the statement asserts the two equalities of
rational numbers

`a_K(ρ↑) = f · (a_E(ρ) + δ · dim_A V)`,

`sw_K(ρ↑) = f · (sw_E(ρ) + (δ + 1 − e) · dim_A V)`.

The coefficient `δ + 1 − e` is computed in `ℚ`. The natural numbers `e`, `f`, `δ`
and `dim_A V` enter through their casts to `ℚ`.

## Original source and derivation

Jean-Pierre Serre, *Local Fields*, translated by Marvin Jay Greenberg, Graduate
Texts in Mathematics 67, Springer, 1979, literature ID
`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`. Printed
page numbers are followed by PDF page numbers.

- Chapter VI, §2, Proposition 4 and its Corollary, pp. 101–102 / PDF
  pp. 108–109: for a character `ψ` of `H` with induced character `ψ*`,
  `f(ψ*) = v_K(𝔡_{E/K}) ψ(1) + f_{E/K} f(ψ)`.
- Chapter III, §3, Proposition 6, p. 50 / PDF p. 57: the discriminant is the
  norm of the different. With the norm of `𝔪_E` equal to `𝔪_K ^ f`, this gives
  `v_K(𝔡_{E/K}) = f δ`, and the Corollary becomes the Artin formula above.
- Chapter VI, §2, Proposition 2 and Corollary 1', pp. 100–101 / PDF
  pp. 107–108: the Artin conductor is the weighted fixed-space codimension sum
  used by the Library.
- Chapter IV, §1, Propositions 1, 2 and 4, pp. 62 and 64 / PDF pp. 69 and 71:
  the `G_i` are normal, `G_0` is inertia, `H_i = G_i ∩ H`, and Hilbert's
  formula `v_L(𝔇_{L/K}) = Σ_{i≥0} (|G_i| − 1)`.
- Chapter III, §4, Proposition 8, p. 51 / PDF p. 58: transitivity
  `𝔇_{L/K} = 𝔇_{L/E} 𝔇_{E/K}`.
- Chapter II, §2, Proposition 3, Corollaries 1 and 2, p. 29 / PDF p. 37:
  `[E : K] = e f` and uniqueness of the extended valuation.

Serre's author errata, *Corrections to J-P. Serre's books* (2019, literature ID
`serre-book-corrections-2019`, SHA-256
`b76739179d067850770081597a8e9ced68135ebf80678876605f471297a4fee5`, Local Fields
entries on PDF pages 2–3), list no correction to these pages.

Serre states Proposition 4 for complex characters. For coefficient fields of
positive characteristic the statement rests on the following fixed-space
computation, which uses no character theory. Since `G_i` is normal and
`H ∩ G_i = H_i`, a function in `coindV φ ρ` fixed by `G_i` is determined by its
values on representatives of the double cosets `H \ G / G_i`, each value lying
in `V^{H_i}`. There are `[G : H] |H_i| / |G_i|` double cosets, so

`dim (ρ↑)^{G_i} = [G : H] (|H_i| / |G_i|) dim V^{H_i}`.

Since `[G : G_0] = f_{L/K}` and `[H : H_0] = f_{L/E}`, the factor
`[G : H] |H_0| / |G_0|` is `f`. Substituting into the sum gives

`a_K(ρ↑) = (f / |H_0|) Σ_{i≥0} (|G_i| − |H_i|) dim V + f a_E(ρ)`.

By Hilbert's formula for `L/K` and `L/E` and transitivity, the sum
`Σ_{i≥0} (|G_i| − |H_i|)` is `v_L(𝔇_{E/K} 𝒪_L) = |H_0| δ`, using
`e_{L/E} = |H_0|`. This gives the Artin formula.

The Swan formula is derived from it. The index-zero term of `a_K` has weight
one, so `sw_K(σ) = a_K(σ) − (dim σ − dim σ^{G_0})`, and likewise over `E`. The
computation above with `i = 0` and `[G : H] = [E : K] = e f` gives
`dim ρ↑ = e f dim V` and `dim (ρ↑)^{G_0} = f dim V^{H_0}`. Subtracting,

`sw_K(ρ↑) = f (a_E(ρ) + δ dim V) − f (e dim V − dim V^{H_0})
  = f (sw_E(ρ) + (δ + 1 − e) dim V)`.

## Scope

The module states neither integrality of the conductors nor the discriminant
form of the formula. It does not treat representations of Weil groups or
virtual representations. Its coefficient fields are those of characteristic
different from `p`.

The pinned environment is Lean 4.35.0, Lean commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
