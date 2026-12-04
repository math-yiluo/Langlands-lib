# Proof of the auxiliary matching pair for cyclic automorphic induction

This module proves `Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement`
(Henniart–Herb, *Automorphic induction for GL(n)*, Theorem 7.9, printed p. 172, with
the construction of Appendix A.1–A.5, printed pp. 185–189). Let `E/F` be a cyclic
extension of p-adic fields with the same absolute ramification index, so `E/F` is
unramified. The pair is built locally: the tests are explicit functions on
`GL_{md}(F)` and `GL_m(E)` supported near a regular elliptic element of integral type.

## Statements

* `pairCount_mul_two`: `pairCount d * 2 = d (d - 1)`, where `pairCount d` counts the
  pairs `i < j` in `Fin d`.
* `kappa_pow_pairCount`: in a commutative group, if `x^d = 1`, then
  `x^{m·m·pairCount d} = x^{md(d-1)/2}`.
* `cyclicInductionAuxiliaryMatching : CyclicInductionAuxiliaryMatchingStatement`.

## Proof

* `pairCount_mul_two`: `pairCount d = Σ_{i<d} (d - 1 - i)` (`Fin.card_Ioi`). Reversing
  the order of summation (`Finset.sum_range_reflect`) gives `Σ_{i<d} i`, and
  `(Σ_{i<d} i) · 2 = d (d - 1)` (`Finset.sum_range_id_mul_two`).
* `kappa_pow_pairCount`: write `P = pairCount d` and `m = k + 1`. Then
  `md(d-1)/2 = mP`. Write `m(m-1) = 2t`. Then `m·m·P = mP + d·(t(d-1))`, because
  `m(m-1)P = t · 2P = t d (d-1)`. So the two powers differ by a power of `x^d = 1`.
* `cyclicInductionAuxiliaryMatching`. Fix `p`, `F`, `E`, `σ₀`, `d`, `m`, `κ`, `b`,
  `e₀`, `χ`, `μ_G`, `μ_H` as in the statement. The fields carry the canonical
  topologies and valuations, as in the statement. The proof applies
  `ResidueRigidity.auxiliaryMatching_core` after supplying its hypotheses:
  1. *Topology.* `F` and `E` are Hausdorff (`PadicField.TopologicalData.fieldT2`).
     `E` has the `F`-module topology (`isModuleTopology_padic_extension`). `F` has
     characteristic zero, as a `ℚ_p`-algebra. The groups `GL_n` are locally compact
     and second countable
     (`PadicField.TopologicalData.generalLinearLocallyCompactSpace`,
     `PadicField.TopologicalData.generalLinearSecondCountableTopology`). The residue
     fields and the Galois group are finite.
  2. *An integral basis.* `PadicField.TopologicalData.exists_integralBasis` gives a
     basis whose coordinates detect integrality; reindex it by `Fin d`. The algebra map
     sends `O_F` into `O_E` (`relativeIntegerMap`). If `algebraMap x` is integral but
     `x` is not, then `x⁻¹ ∈ O_F` maps to a unit of `O_E`. The map
     `relativeIntegerMap` reflects units, so `x⁻¹` is a unit and `x` has valuation
     `1`, a contradiction. Hence the basis is an `IsIntegralBasis`.
  3. *Uniformizers and residue fields.* A uniformizer `ϖ` of `F` exists because `O_F`
     is a discrete valuation ring. Its image is a uniformizer of `E`, since the
     ramification indices agree (`irreducible_relativeIntegerMap`). Also
     `|k_E| = |k_F|^d` (`residueCardinality_eq_pow_finrank`).
  4. *The character `κ`.* A unit `v` of `O_F` has order `0`
     (`mem_unitSubgroup_iff_ord_eq_zero`). In the unramified extension it is therefore
     a norm (`LocalClassField.unramifiedNormMembership`), so `κ(v) = 1`. For every
     `c ∈ Fˣ`, `c^d` is the norm of `c` viewed in `E` (`Algebra.norm_algebraMap`), so
     `κ(c)^d = 1`.
  5. *The central character.* Put `χ' = χ · κ^{md(d-1)/2}`. Its kernel contains the
     intersection of the kernel of `χ`, which is open because `χ` is locally constant,
     with the open unit group (`isOpen_unitSubgroup`).
  6. The core theorem gives `φ` and `f`. The spans of supercuspidal coefficients pass
     to the spans of the statement, in its universes, by
     `span_isSupercuspidalCoefficient_le`. The central character of `φ` is `χ'`, as
     required. The central character of `f` is `κ(c)^{m²·pairCount d} χ'(c)⁻¹`, which
     equals `χ(c)⁻¹` by `kappa_pow_pairCount` and `κ(c)^d = 1`. All other conclusions
     are those of the core theorem.
