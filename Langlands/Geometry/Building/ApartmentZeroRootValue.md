# Root-group points of value zero at an apartment point

Lean module: `Langlands.Geometry.Building.ApartmentZeroRootValue`, namespace
`Langlands.Geometry.Building.KPApartmentData`.

## Setting

`D : KPApartmentData i ω` is an apartment class of root-datum valuations for a torus
`i : S → G` over a field `k` and an order `ω : kˣ → ℝ`. A point `x : D.Apartment` assigns to
each character `a` of `S` and each rational point `g` of `G` a value `x.val a g` in
`ℝ ∪ {∞}`.

## Definition

- `HasZeroRootValue x a`: some rational point `g` of the root group `U_a` (`rootGroupPoints i a`)
  has value `x.val a g = 0`.

In Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), the point `x` of an
apartment is special when, for every relative root `a`, a reflection fixing `x` exists along
`a` (Definition 1.3.39 and Proposition 6.4.11). A zero value at `a` or `2a` produces such a
reflection, by the results below.

## Results

- `HasZeroRootValue.mem_relativeRoots`: a zero value at `a` forces `a ∈ relativeRoots i`.
  Outside the relative roots the value is `∞` (`eq_top_of_not_mem_roots`).
- `HasZeroRootValue.exists_ne_one`: the point of value zero can be taken different from `1`,
  because the value of `1` is `∞` (`eq_top_iff`).
- `HasZeroRootValue.weylAction h n hn`: let `n` be a normalizing point with `n • x = x`. Then
  `x` has a zero value at `weylAction i n a`. The conjugate `n g n⁻¹` lies in the root group of
  `weylAction i n a` (`conj_mem_rootGroupPoints`). Its value is that of `g`, by
  `val_smul`, `RootFunctionFamily.smul_apply` and `weylAction_inv_apply_apply`.
- `HasZeroRootValue.exists_reflection hG hi hE h`: assume `G` is connected reductive, `i` is a
  maximal split torus and opposite factor pairs exist (`HasOppositeFactorPairs`). A zero value
  at `a` gives a normalizing point `n` and a cocharacter `ν` with:
  - `n • x = x`;
  - `⟨a, ν⟩ = 2`;
  - `weylAction i n χ = χ - ⟨χ, ν⟩ • a` for every character `χ`.

  The point `n` is the product `p₁ g p₂` of an opposite factor pair of a nontrivial point `g`
  of value zero. Its coroot is `IsOppositeFactorPair.coroot`, with properties from
  `coroot_spec`. It fixes `x` by the published `oppositeFactorPair_smul_eq_self`.
- `HasZeroRootValue.exists_reflection_of_two_smul hG hi hE h`: the same conclusion from a
  zero value at `2 • a`. Apply `exists_reflection` at `2a` to get `n` and `ν`, then take the
  cocharacter `2 • ν`.
