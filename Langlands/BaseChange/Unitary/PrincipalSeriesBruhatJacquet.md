# The Weyl filtration of the Jacquet module of a principal series from Bruhat data

For Borel data `B` (closed subgroups `P = M ⋉ U` of `G`; namespace
`PrincipalSeries.BorelData`), `B.JacquetStatement` says that for every smooth character `χ`
of `M` the Jacquet module of the normalized induction `I(χ)` carries a filtration indexed by
the Weyl group `W = N_G(M)/(Z_G(M) ⊓ N_G(M))` whose graded pieces are the lines on which
`M` acts by `δ_B^{1/2} χ^w`. This is the filtration of Casselman, *The unramified principal
series of p-adic groups I*, Compositio Math. 40 (1980), §2, obtained from
the Bernstein–Zelevinsky geometric lemma.

## Main result

`BorelData.jacquetStatement_of_bruhat`: let `G` be locally compact, Hausdorff, σ-compact and
nonarchimedean, with `P \ G` compact and `W` finite. Assume

* `hlim`: `U` is a limit of compact subgroups;
* `hproj`: the Levi projection `P → M` is continuous;
* `rep : W → N_G(M)` is a section of the quotient map, and `w ↦ P (rep w)⁻¹ P` is a bijection
  from `W` onto the double cosets `P \ G / P` (Bruhat decomposition);
* `hx`: if `h ∈ U` and `x⁻¹ h x ∈ P` for `x = rep w`, then `x⁻¹ h x ∈ U`;
* `hmod`: for all `w` and `l ∈ M`,
  `δ_B(l) · δ_B(x⁻¹ l x) = δ_{U_x}(l)²` with `x = rep w`, where `U_x = U ∩ x U x⁻¹` is
  `cellRadical x` and `δ_{U_x} = cellModulus x` is the modulus of conjugation on it.

Then `B.JacquetStatement` holds.

## Definitions

* `leviConj x l = x⁻¹ l x` for `x ∈ N_G(M)`, an automorphism of `M`.
* `cellRadical x = U ⊓ x U x⁻¹` (`mem_cellRadical`: `h ∈ U` and `x⁻¹ h x ∈ U`); it is closed
  (`isClosed_cellRadical`) and normalized by `M` (`le_normalizer_cellRadical`).
* `cellModulus x : M →* ℝ≥0ˣ`, the Haar modulus of conjugation by `M` on `cellRadical x`.

## Proof

The Library's support filtration of the Jacquet functor applied to normalized induction
(`Aubert.General.jacquetSupportFiltration`), taken along an ordering of the `P`-orbits on
`G` (`Geometric.closedSubgroupOrbitOrdering`) whose representatives are the `rep w`, has
one graded piece for each double coset. For the double coset of `x = rep w`, the graded
piece is identified with the orbit piece of the geometric lemma (`jacquetOrbitIso`). The
orbit piece is the representation of `M` given by a coefficient character
(`orbitCoefficient`, built from `χ ∘ Ad(x⁻¹)` and Haar moduli); this coefficient is trivial
on `U ∩ x P x⁻¹` (`orbitCoefficient_kernel`), which by `hx` equals `cellRadical x`
(`intersectionEquiv`), so the orbit piece is a line (`orbitGradedEquiv`). The ratio of the
Haar moduli of `U ∩ x P x⁻¹` and of `U` is computed by `splitKernelHaarRatio_eq`, and with
`hmod` the three Haar scalars of the orbit piece multiply to one (`orbitScalar_eq_one`).
Twisting by the half modulus `δ_B^{1/2}` (`halfCharacter`, `jacquetTwistEquiv`) identifies
the line with `δ_B^{1/2} χ^w` (`weightEquiv`, `weylCharacter_mk`).
