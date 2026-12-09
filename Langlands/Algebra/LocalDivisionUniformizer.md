# A uniformizer of a local division algebra

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K` of reduced degree `d`. The integer order `ordD K D` of `D` (from
`Langlands.Algebra.LocalDivisionLattices`, the order of the reduced-norm valuation
`localReducedNormIntValuation K D`) takes the value `1` on some element. So `ordD` maps `Dˣ`
onto `ℤ`, and the lattices `lattice K D j` (`0` together with the nonzero `x` with
`j ≤ ordD K D x`) are the powers of the maximal ideal of the valuation ring. As a uniformizer
of `K` has order `d` in this normalization, `D` has ramification index `d` over `K`; its residue
field has degree `d` over that of `K` as well. These are the standard facts on central division
algebras of reduced degree `d` over a local field, found in J.-P. Serre, *Local Fields* (1979).
Ch. XII, §2, Proposition 2, printed p. 183, assumes that the residue field `K̄` of the complete
discretely valued field `K` is perfect (`K` itself need not be: `𝔽_p((t))` is covered, its
residue field `𝔽_p` being finite). Under that hypothesis it shows that `D` contains a maximal
subfield unramified over `K`, of degree `d`. Exercises 2–3 there, printed pp. 183–184, under the
same hypothesis on `K̄`, give the resulting relations between the ramification index and the
residue degree. For a residue field that is quasi-finite, in particular finite, as for every
nonarchimedean local field, Ch. XIII, §3, Corollary 3 to Proposition 7, printed p. 194, shows
that every extension of `K` of degree `d`, in particular the unramified one, embeds in `D`.
Exercise 1(a)–(b) there, printed p. 195, gives in Serre's notation that `D` has ramification
index `d` with commutative residue field, so that the residue field has degree `d` over that of
`K`, and that the reduced norm of a uniformizer of `D` is a uniformizer of `K`, so that the
valuation of the reduced norm maps `D*` onto `ℤ`. The Lean proof below does not use these
references: its input is the Library's subfield of degree `d` with full residue field
(`exists_localDivision_fullResidue_reducedDegree_cyclic_subfield`).

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

- `localDivisionValuationLayerRepresentative_ne_zero_of_subfield`: if `ι : L →ₐ[K] D` embeds a
  field `L` of degree `d` over `K` whose residue map onto the residue ring of `D` is
  surjective, then each layer representative `localDivisionValuationLayerRepresentative K D i`,
  `i < d`, is nonzero.
- `exists_localReducedNormIntValuation_eq_exp_neg_one`: some `x : D` has
  `localReducedNormIntValuation K D x = exp (-1)`.
- `exists_ordD_eq_one`: some nonzero `ϖ : D` has `ordD K D ϖ = 1`.
- `uniformizer K D`: a fixed such element (chosen by `Classical.choose`), with
  `uniformizer_ne_zero` and `ordD_uniformizer : ordD K D (uniformizer K D) = 1`.
- `ordD_uniformizer_zpow`: `ordD K D (ϖ ^ k) = k` for every `k : ℤ`.
- `uniformizer_zpow_mul_mem_lattice_iff` and `mul_uniformizer_zpow_mem_lattice_iff`: for
  `k j : ℤ`, `ϖ ^ k * x ∈ lattice K D (j + k)` and `x * ϖ ^ k ∈ lattice K D (j + k)` are each
  equivalent to `x ∈ lattice K D j`.
- `mem_lattice_one_iff_lt_one`: `x ∈ lattice K D 1` if and only if
  `localReducedNormValuation K D x < 1`, so `lattice K D 1` is the maximal ideal of the
  valuation ring `lattice K D 0`.

## Proof

The layer representatives come from `Langlands.Algebra.LocalDivisionDegree`: for `i < d`, `localDivisionValuationLayerRepresentative K D i` is an element of value
`exp (-i)` if such an element exists, and `0` otherwise. Over a subfield `L` as in the first
statement, these `d` elements span `D` as a left `L`-vector space
(`localDivisionSubfield_layer_span_eq_top`). Since `[D : K] = d²` and `[L : K] = d`, the
dimension of `D` over `L` is `d`, so the `d` spanning vectors are linearly independent and in
particular nonzero.

For the value `exp (-1)`: if `d = 1`, the element of `K` given by
`exists_localDivision_scalar_valuation_step` (an element of `K` whose value in `D` is
`exp (-d)`) has value `exp (-1)`. If `d ≥ 2`, take the subfield of degree `d` with full residue field given by
`exists_localDivision_fullResidue_reducedDegree_cyclic_subfield`. The layer representative of
index `1` is nonzero, so by its definition some element has value `exp (-1)`.

The remaining statements follow from the multiplicativity of `ordD` (`ordD_mul`, `ordD_inv`,
`ordD_one`), by induction on `k` for the powers, and from the description
`x ∈ lattice K D j ↔ j ≤ ordD K D x` for `x ≠ 0` (`mem_lattice_iff_of_ne_zero`).
