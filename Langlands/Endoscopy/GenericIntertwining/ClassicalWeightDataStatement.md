# The weight data of the p-adic classical groups

`ClassicalWeightDataStatement` states, for the matrix models of the quasi-split p-adic
classical groups read through their Tits frames, the two properties that make the frame
weight data of [ClassicalWeightData](ClassicalWeightData.md) compute Arthur's normalizing
factors. Its source is J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.2) and
(2.3.3), p. 80; for unitary groups, C. P. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, Mem. AMS 235 (2015), §3.3, (3.3.3) (numbering of
arXiv:1206.0882v5, p. 51), which uses the same contragredient `ρ^∨_{P'|P}`. This file states
the theorem and does not prove it.

For each standard Levi subgroup `M` of each model there are two clauses:

1. **Exponents.** For every uniformizer `ϖ` of `F` there are block characters `wt` with
   `ExponentsMatch` for the block valuation of `M` (module
   [BlockValuation](BlockValuation.md)). Then the twist `π_s = π ⊗ q^{-∑_i s_i H(m)_i}` of the
   block valuation is `π_{λ_s}` with `λ_s = ∑_i s_i wt_i`, and `blockExponent wt β s` is
   `⟨λ_s, β⟩`.
2. **Partition.** `WeightPartition` holds for `M`, among the parabolic subgroups
   `parabolicsWithLevi std M` with Levi factor `M`, where `std` is the family of standard
   parabolic subgroups of the model.

With both clauses, `normalizingFactor_frameWeightData` gives Arthur's (2.3.3): the
normalizing factor `r_{Q'|Q}(φ_λ)` of the frame weight data is the product of the rank-one
factors over the weights of `ρ^∨_{Q'|Q}`.

## The three families

Let `F` be a p-adic field with residue cardinality `q_F`, and let `ord` be the normalized
order of the canonical local-field structure.

- **`Sp_{2n}` and `SO_{2n+1}`.** The group is `SplitBC.points b n F`, the standard Levi
  subgroup is that of a cut `c` (`SplitBC.standardParabolic F c`), the frame is
  `BC.frame F b n` and the Levi datum is `BC.level b c`. The block valuation is
  `splitBCBlockValuation F b c`, with `q = qF = q_F`.
- **Quasi-split `SO_{2m+2}`.** The group is `EvenOrthogonal.MatrixModel.points m d` for a
  unit `d` of `F` (the model is split when `d` is a square). The frame `Even.frame m d ρ hρ`
  has coordinates in a field `K ⊇ F` of characteristic zero that contains a square root `ρ` of
  `d`. The standard Levi subgroup is that of a standard flag `s`, with Levi datum
  `Even.level s ρ` and block valuation `evenOrthogonalBlockValuation F s`, and `q = qF = q_F`.
  The uniformizer enters through its image in `K`.
- **Quasi-split unitary groups.** For a quadratic extension `E/F`, the group is
  `QuasiSplitUnitary.points F E b n` (of size `2n` or `2n + 1` according to `b`), the
  standard Levi subgroup is that of a cut `c`, the frame is `Unitary.frame F E b n` with
  coordinates in `E`, the Levi datum is `Unitary.level b c` and the block valuation is
  `unitaryBlockValuation F E b c`. Here `q = q_E`, the residue cardinality of `E`, while
  `qF = q_F`, and the uniformizer of `F` enters through its image in `E`.

## Expected block characters

The statement asserts only that block characters exist. The natural ones are as follows. For
`x ∈ M̂.splitCenter` let `m_x ∈ M` be the element read by the frame as `torus k K x ϖ`. In the
models of `Sp_{2n}`, `SO_{2n+1}` and `SO_{2m+2}`, `q = qF`, so `wt i` must represent the linear
form `x ↦ H(m_x)_i` on `M̂.splitCenter` under the dot product. The dot product is positive
definite, so such a `wt i ∈ M̂.splitCenter` is unique when it exists. `H(m)_i` is the order of
the determinant of the `i`-th diagonal block of `m`, and `ord ϖ = 1`. So where the block
valuation reads `m_x` in the coordinates of the frame, `H(m_x)_i = ∑_{j ∈ i} exponent k x j`
over the diagonal positions `j` of block `i`. Then for a block of the general linear part
`wt i` is the indicator vector of the coordinates of the block, the dual block gets its
negative, and the middle block gets zero.

In the unitary model, `H` uses the order of `E`, and `ϖ` has order `e = e(E/F)` there. Also
`q_E = q_F^f` with `f = f(E/F)`, and `e f = 2`. So `q_E^{-s H} = q_F^{-2 s (H / e)}`, and `wt i`
represents twice the form `x ↦ ∑_{j ∈ i} exponent k x j`. Split central cocharacters take
opposite values on mirror coordinates, so for a general linear block `i` with mirror block `i'`
this is `v_i - v_{i'}`, where `v_i` is the indicator vector of block `i`.

In the even orthogonal model with `d` a square, a flag can leave a split middle factor
`SO_2 ≅ GL_1`. Its cocharacter lies in `M̂.splitCenter`, but the block valuation is trivial on
that factor (see the exception in [BlockValuation](BlockValuation.md)). The forms above vanish
on it, so the block characters are orthogonal to it, and the twists of the block valuation are
the `π_λ` with `λ` trivial on that factor.
