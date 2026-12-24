# The cell decomposition of the inner face terms, with outer inclusions

The module `Langlands.Endoscopy.Weighted.FacetFaceCellsOuter` states `FaceCellsOuterStatement`.
It does not prove it. It differs from `FaceCellsStatement` (module `FacetFaceCells`) in the
compacts of the cells: here each cell compact comes with an inclusion into a compact of the outer
datum `Y₀` at the cell position, and the cell tests act on the permutations of the outer grade
`t₀.grade (v' c) d`; `FaceCellsStatement` uses the identity inclusions and the grade of `s`.

## Source

Waldspurger, *Endoscopie et changement de caractéristique : intégrales orbitales pondérées*,
Ann. Inst. Fourier 59 (2009), §5.3, proof of Lemme 5.1 (pp. 1787–1791). The proof is an
induction on the Levi datum `D_L`. After the splitting 5.3(1) of the weight `v^Q_M` along the
faces `Σ_{Q'}` of `Σ_Q`, the term of the face `Σ_Q` itself is `J^L_M(X, f)` (p. 1787). For a
face `Σ_{Q'} ≠ Σ_Q`, with Levi datum `D_{L'} < D_L`, the proof

1. decomposes the integral over `T_X\L_d` into a sum, over a set `M` of representatives `n` of
   double cosets, of integrals over the cells `T_X\(Q'_d ∩ L_d) n_F L_{d,v}` (Lemme 3.11), puts
   `v' = n_R(v)` and changes variables from `G_{d,v}` to `G_{d,v'}` and to
   `l = l'u'yn_F` with `l' ∈ T_X\L'_d`, `u'` in the unipotent radical `U'_d` of `Q'_d ∩ L_d` and
   `y ∈ L_{d,v'}`, with constant Jacobian `c₁` (expression (3), p. 1788);
2. transports the test to `ν₁` (4), simplifies the weight and the heights, and integrates over
   `G_{d,v'}` against the kernel `u^Q_{Q'}`, which replaces the test by `ν₂` (5)–(7);
3. integrates over `U'_d` through its Lie algebra and projects the test, `ψ ↦ ψ_{Q'∩L}`, which
   gives `ν₃` and the constant `c₂`, independent of the field by 4.1 (8)–(9), p. 1791.

Expression (9) has the form of Lemme 5.1(ii) for the data `D_L`, `D_{L'}`, `Σ_{Q'} ∩ Σ_L`, the
weight `v^{Q'}_M` agreeing on `L_d` with `v^{Q'∩L}_M`, so that the induction hypothesis applies
to it. `FaceCellsOuterStatement` records the outcome of steps 1–3: the term of a face `Σ_{Q'} ≠ Σ_Q`
is a combination, with field-independent coefficients and data, of integrals to which the
induction applies.

## The statement

Fix the data and hypotheses of `FaceAverageStatement`: the transports `t₀`, `t`, `s`, the
positions `v₀`, `v`, the depth `d`, inherited data `Y`, `Y'` over the two local fields `F`, `F'`,
rational parabolics `J`, `J'` with Levi roots `T`, slices `L`, `L'` of them, averaging compacts
`U`, `U'` with inclusions `i`, `i'`, and a test `ψ`. Fix also inner faces `a j` of `J` and
families `Q`, `Q'` of parabolics with `J.Splits Q` and `J'.Splits Q'` (module
`FacetWeightSplit`), as given by `FaceSplittingStatement`. The term of the face `j` is
`L.innerTerm z hz m₀ Q U i ψ j` (module `FacetFaceTop`): the normalized integral over `U` of the
weighted orbital integral of the slice for the weight of the face `Q j` and its kernel.

The statement asserts that for each `j` there are

- a number `m` of cells and, for each cell `c`, roots `q₂ c`, a position `v' c`, a transport
  `s₂ c` on the Levi roots `(a j).levi` of the face, a residual group `Z₂ c` of `s` at `v' c`, a
  residual group `Z₀₂ c` of the outer transport `t₀` at `v' c`, a test `ψ₂ c` on
  `s.flat e (a j).levi`, the permutations of the outer grade `t₀.grade (v' c) d` and the grade
  `(s₂ c).grade (v' c) d`, and a coefficient `κ c ∈ ℂ`, the same for `F` and `F'`;
- such that `v' c` is a position of `s` and of `t₀`, the grades `s.grade (v' c) d`,
  `(s₂ c).grade (v' c) d` and `t₀.grade (v' c) d` are finite, and, if `v` is admissible for `t`
  at depth `d`, then `v' c` is admissible for `s` at depth `d`;
- over `F`: parabolics `J₂ c` of the ambient datum `L.inherited` of the slice (whose group is the
  Levi of `J`), with Levi roots `(a j).levi` and roots `q₂ c`, slices `L₂ c` of `J₂ c` for
  `s₂ c`, `v' c`, `d`, compacts `U₂ c : L.inherited.At (Z₂ c)`, compacts
  `U₀₂ c : Y₀.At (Z₀₂ c)` of the outer datum and inclusions `i₂ c : (U₂ c).Inclusion (U₀₂ c)`,
  such that for every point
  `z` regular for `R`, every centralizer condition `hz` and every orbit measure `m₀` there are
  centralizer conditions `hz₂ c` and orbit measures `m₂ c` with

  `L.innerTerm z hz m₀ Q U i ψ j = ∑ c, κ c * (L₂ c).integral z (hz₂ c) (m₂ c) (U₂ c) (i₂ c) (ψ₂ c)`;
- over `F'`: the same for `L'`, `Q'`, `U'`, `i'` and the outer datum `Y₀'`, with the same cell
  data `m`, `q₂`, `v'`, `s₂`, `Z₂`, `Z₀₂`, `ψ₂`, `κ`.

## Correspondence with the source

- The cells `c` are the representatives `n ∈ M` of Lemme 3.11, and `v' c` is `n_R(v)`.
- The parabolic `J₂ c` is `Q'_d ∩ L_d`, a parabolic of `L_d` with Levi `L'_d`; the slices and
  integrals of `L.inherited` are those of the group `L_d` with the compact `K ∩ L_d`.
- The compact `U₂ c` is the group `L_{d,v'}` over which (9) integrates, and the normalized
  integral `Slice.integral` divides by its volume; `κ c` is `c₂` up to this normalization.
- The test `ψ₂ c` is `ν₃`. The statement requires one test for both fields, as the source uses
  one map `ν₃` on the residual data for both fields.
- The inclusions `i₂ c` record how a point `y ∈ L_{d,v'}` acts on the outer residual group
  `Ḡ_{d,v'}`: the integral (6) over `G_{d,v'}` defining `ν₂` uses `π_{d,v'}(y)` and
  `π_{d,v'}(y⁻¹x)`, so the test sees the outer grade `t₀.grade (v' c) d` and not only the grade of
  `s`.

The conclusion is stated in the form used by an induction on the Levi roots: the lower data
`J₂ c`, `L₂ c`, `U₂ c`, `U₀₂ c`, `i₂ c` are data of `FaceAverageStatement` for the ambient datum
`L.inherited` (which has the same `S`, `W`, `v₀`, `e` as `Y₀`), the outer data `Y₀`, `Y₀'`, the
transport `s₂ c` and the position `v' c`. The position and finiteness hypotheses at `v' c` are
part of the conclusion; the invariance of `s` and its position `v₀` follow from the restriction
`L.restriction` of the slice.
