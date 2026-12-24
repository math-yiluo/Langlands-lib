# The inner face terms as sums over the cells of a parabolic of the Levi

This module sums the cell contributions of `FacetLowerCell` over a cell decomposition. It writes
the inner term of a face of a facet parabolic as a combination of slice integrals in the Levi.
This is the form of formula (9) in the proof of Lemme 5.1 of Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées* (2009), §5.3, pp. 1788–1791.
The facts the source uses on the cells are hypotheses of the theorems here. The module
`FacetFaceCellsOuterProof` derives them from statements of the Library.

## Flats of a restricted transport

- `Transport.Restricts.flat_eq`: if `t` restricts to `s`, then `s.flat e S' = t.flat e S'`. A
  flat depends on the transport only through its weights, and `Restricts.weight` says the
  weights agree.
- `Transport.Restricts.liftFlat hs H` is a vector `H` of a flat of `s`, regarded as a vector
  of the same flat of `t`. `coe_liftFlat` states that the underlying vector is unchanged.

## The sum over the cells

Fix a slice `L` of a parabolic `J`, an inner face `j` with parabolic `Q' j`, and a parabolic
`J₂` of the Levi with Levi roots those of the face. Fix also a compact `U₁` of the Levi with an
inclusion `j₁` into `U`, and representatives `r c` of cell motions `a' c` for `j₁.trans i`
whose cells partition the group (`J₂.Cells (j₁.trans i) r`). For each cell take a slice
`L₂ c` of `J₂` at the target of `a' c` and a radical measure `M c` of `J₂` at the moved compact.

- `Slice.innerTerm_eq_sum_cells`: the inner term of the face `j` equals
  `∑ c, (mes(K'_c) / J₂.leviMass U₁ n_c) · (L₂ c).integral … K'_c … (ψ₂ c)`, provided each test
  `ψ₂ c` satisfies the hypothesis `hψ` of `innerTerm_cell` (module `FacetLowerCell`). Here
  `K'_c` is the moved compact of `r c` and `n_c = (r c).n`. The proof writes the inner term as
  `disc · ∫ innerMean` (`innerTerm_eq_integral`) and splits the integral along the cells
  (`integral_eq_sum_cells`, module `FacetLeviCells`). Each term is then `innerTerm_cell`.
- `Slice.innerTerm_eq_sum_slices`: the same formula with a test for each cell built from a
  function `Φ c` of a height and an outer permutation that equals the translated kernel test of
  the cell (`hΦ`). The test is
  `ψ₂ c H σ' = radicalTest (Φ c (lift H) (τ⁻¹ σ' τ) ∘ (a' c).move⁻¹)`, where `lift H` is `H`
  regarded as a height of `Q' j` (`liftFlat` along `L.restriction`) and `τ` is the outer move
  `(a' c).outerMove d`. Besides the hypotheses of `innerTerm_eq_sum_cells`, the theorem needs
  the heights of `Q' j` and `J₂` to agree on the Levi (`hv`). It also needs the image under
  `J.l` of an element of the Levi fixing `v₀` to fix `v₀` (`hn`), so that the image of `n_c` is
  integral.
  - Proof, height: for `g ∈ K'_c` the height of `Q' j` at `n_c (n_c⁻¹ g n_c)` is its height at
    `g n_c`. The integral point `n_c` is dropped by `heightVector_mul_integral`, and the result
    is the lift of the height of `J₂` at `g` by `hv`.
  - Proof, permutation: the outer action of `n_c⁻¹ g n_c` is `τ⁻¹ σ' τ` with `σ'` the outer
    action of `g` on the target (`Representative.outer_action`, module `FacetDoubleCosets`).
- `Slice.exists_sum_slices`: the data of `innerTerm_eq_sum_slices` other than the orbit are
  fixed, and the coefficients `κ` and tests `ψ₂` are given by the formulas above (`hκ`, `hψ₂`).
  Then for every `z` regular for `R`, every stabilizer bound `hz` and every orbit measure `m₀`
  there are stabilizer bounds and orbit measures of `J₂` with
  `innerTerm = ∑ c, κ c · (L₂ c).integral z … (ψ₂ c)`. They are `centralizer_le` and the orbit
  measure of `exists_orbitMeasure` (module `LeadingLeviOrbit`). The radical Haar measure comes
  from `exists_unipotentHaar`. The orbit of a point regular for `R` is closed
  (`RationalLie.closed_orbit_semisimple_local`), and regularity for `R` implies regularity for
  the smaller set `T`.
