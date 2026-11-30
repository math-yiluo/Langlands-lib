# Coordinates of a lattice chain in a relative splitting basis

The module `Langlands.BushnellKutzko.RelativeSplittingCoordinates` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) reads a lattice chain normalized by a field in a
basis that splits it. Throughout, `F` is a nonarchimedean local field, `V` an `F`-vector space,
`𝓛 = (L_t)` an `𝔬_F`-lattice chain in `V`, and `E` a field containing `F` that acts on `V` and
whose units normalize `𝓛` (`hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer`). The index
`ν(v) = 𝓛.index hπ v` of a nonzero vector is the largest `t` with `v ∈ L_t`.

This is the coordinate description of an `E`-normalized order of Bushnell–Kutzko, *The
admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, (1.2.1)–(1.2.4), printed
pp. 24–25, and (1.2.8)–(1.2.10), printed pp. 26–27 (PDF page = printed page + 12), written
with indices and shifts in place of a `(W, E)`-decomposition.

## The shift of a scalar

- `StratumEquivalence.shift 𝓛 hL a` is the integer `s(a)` with `a L_t = L_{t + s(a)}` for `a ≠ 0`, namely
  `(𝓛.fieldShift E hL (Units.mk0 a _)).toAdd`; by convention `s(0) = 0`.
- `StratumEquivalence.shift_of_ne_zero`, `shift_units`: the definition for `a ≠ 0` and for a unit of `E`.
- `shift_mul`: `s(a b) = s(a) + s(b)` for nonzero `a, b`.
- `smul_mem_iff`: for `a ≠ 0` and `v ≠ 0`, `a • v ∈ L_t` if and only if `t ≤ ν(v) + s(a)`.
- `index_smul`: `ν(a • v) = ν(v) + s(a)`.
- `shift_nonneg_of_integer`: `s(x) ≥ 0` for `x` in the integers `𝔬_E = subfieldIntegers F E`.
- `not_isUnit_of_shift_pos`: an element of `𝔬_E` with positive shift is not a unit.

For a finite extension `E/F` and an irreducible `ϖ ∈ 𝔬_E`:

- `shift_uniformizer`: `s(ϖ)` is the period `e` of `𝓛.subfieldChain E hL`, the same lattices
  seen as a chain over `𝔬_E`.
- `exists_factorization`: a nonzero `a` is `u ϖ^n` with `u ∈ 𝔬_E^×`, and `s(a) = n e`.
- `shift_zpow`: `s(ϖ^n) = n e`.
- `exists_integer_of_shift_nonneg`: a scalar with `s(a) ≥ 0` lies in `𝔬_E`.

## Splitting families

`Splits E 𝓛 w`, for a family `w : ι → V` over a finite type `ι`, says that a lattice `L_t`
containing a combination `∑ c j • w j` with coefficients in `E` contains every term
`c j • w j`. For `ι = Fin n` this is the Library's `RelSplits` (`splits_of_relSplits`). The
property is preserved by reindexing (`Splits.reindex`) and by rescaling the vectors by
scalars of `E` (`Splits.smul`).

For an `E`-basis `w` with `Splits E 𝓛 w`:

- `repr_smul_mem`: if `v ∈ L_t`, every term `w.repr v j • w j` lies in `L_t`.
- `mem_lattice_iff`: `v ∈ L_t` if and only if every term `w.repr v j • w j` lies in `L_t`.
- `toLin_mem_endFiltration` (**entrywise criterion**): let `X` be a matrix over `E` such that
  every nonzero entry satisfies `ν(w l) + s ≤ ν(w j) + s(X j l)`. Then the `E`-linear
  endomorphism `Matrix.toLin w w X`, restricted to `F`, lies in `𝓛.endFiltration s`, the
  endomorphisms `x` with `x L_t ⊆ L_{t+s}` for all `t`.
  Proof: for `v ∈ L_t` the image is the sum of the terms `(X j l * r l) • w j`, `r = w.repr v`.
  A nonzero term has `r l • w l ∈ L_t`, so `t ≤ ν(w l) + s(r l)` by `smul_mem_iff`, and then
  `t + s ≤ ν(w j) + s(X j l) + s(r l)`, which is membership in `L_{t+s}`.
- `entry_of_toLin_mem_endFiltration`: conversely, if `Matrix.toLin w w X` lies in
  `𝓛.endFiltration s`, every nonzero entry satisfies that inequality. Apply the endomorphism
  to `w l ∈ L_{ν(w l)}` and split the image.
