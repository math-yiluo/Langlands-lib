# A matching cuspidal test selecting a supercuspidal pair on both sides

The module `Langlands.JacquetLanglands.SupercuspidalMatchingTraceSelection` proves
`exists_supercuspidalMatchingTraceSelection`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `D` a central division algebra
over `F` of reduced degree `n > 0`, `μ`, `ν` Haar measures on `GL_n(F)` and `Dˣ`, and `π`, `τ` a
Jacquet–Langlands pair (`IsJacquetLanglandsPair F D n π τ`) with `π` square-integrable and
supercuspidal. Let `ρ i` (`i` in a finite type) be irreducible admissible representations of
`Dˣ` and `σ l` (`l` in a finite type) irreducible admissible representations of `GL_n(F)`.
Assuming `SupercuspidalCoefficientDivisionMatchingTraceStatement`, there are test functions
`f` on `GL_n(F)` and `f'` on `Dˣ` such that

- `f` has vanishing constant terms and `f`, `f'` match (`AreMatching μ ν f f'`);
- `tr τ(f') ≠ 0` and `tr π(f) = (-1)^(n-1) tr τ(f')`;
- `tr ρ i (f') = 0` whenever `ρ i` is not equivalent to `τ`;
- `tr σ l (f) = 0` whenever `σ l` is not equivalent to `π`.

## Proof

1. *A coefficient with nonzero trace.* As in the selection lemma of
   `Langlands.JacquetLanglands.SupercuspidalMatchingSelection`, the form of
   `Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient` gives a vector `v` and a smooth
   functional `ℓ` with `ℓ(v) ≠ 0` and `tr π(f₀) ≠ 0` for the determinant cutoff `f₀` of the
   inverse coefficient of `(v, ℓ)` (`distribution_cutoff_self`). A vector `w` and a smooth
   functional `k` of `τ` with `k(w) = ℓ(v)` are chosen, and
   `SupercuspidalCoefficientDivisionMatchingTraceStatement` gives `a ≠ 0` such that `f₀` and
   `f'₀ = a · (reduced-norm cutoff of (w, k))` match, `f₀` has vanishing constant terms and
   `tr π(f₀) = (-1)^(n-1) tr τ(f'₀)`. In particular `tr τ(f'₀) ≠ 0`.
2. *Scalar filters.* For a finite set `S` of pairs `(b, c) ∈ Fˣ × ℂ`, replacing `(g, g')` by
   `(z_b g - c g, z'_b g' - c g')`, with `z_b`, `z'_b` the scalar matrices and scalar units of
   `b` acting by left translation, keeps matching (`AreMatching.scalarTranslate`,
   `AreMatching.sub_smul`) and vanishing constant terms, and multiplies the trace of a
   representation with central character `χ₁` by `χ₁(b) - c`
   (`distribution_leftTranslate_of_scalar`). The private lemma `exists_scalarFilter` records the
   product of these factors for `π`, `τ` and the two families.
3. *Choice of the filters.* With `ϖ` a scalar of order one, the set `S` contains `(ϖ, χ_i(ϖ))`
   for every `i` whose central character differs from that of `τ` at `ϖ`, and, for every `l`
   whose central character `χ_l` differs from that `χ` of `π`, a pair `(b_l, χ_l(b_l))` with
   `χ_l(b_l) ≠ χ(b_l)`; such `b_l` exists because the centre of `GL_n(F)` is the group of scalar
   matrices (`Matrix.GeneralLinearGroup.center_eq_range_scalar`). The central characters of `π`
   and `τ` agree on scalars (`IsJacquetLanglandsPair.scalarCharacter_eq`), so the factor for
   `π` equals the factor for `τ` and is nonzero; the trace relation and `tr τ ≠ 0` persist.
4. *Vanishing.* If `ρ i` is not equivalent to `τ`, either its central character differs from
   that of `τ` at `ϖ`, and its factor vanishes, or it agrees, and the trace of the cutoff
   vanishes by the orthogonality of `DivisionCutoff.distribution_cutoff_eq_zero_of_uniformizer_eq`.
   If `σ l` is not equivalent to `π`, either its central character differs from `χ`, and its
   factor vanishes, or it equals `χ`, and the trace of the cutoff vanishes by
   `SupercuspidalCutoff.distribution_cutoff_eq_zero`.

## Source

The model for this selection is the isolation of a supercuspidal factor in the simple trace
formula of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*
(1984), Section B.1.a–b, printed pp. 78–79; there the supercuspidal place lies outside the set
`S` of division places, whereas here the cutoff is taken at a division place. The signed
relation between the characters of a Jacquet–Langlands pair is that of the Introduction, c,
printed p. 34. The identity between the traces of the selected cutoff tests is not derived from
that source: it is the premise `SupercuspidalCoefficientDivisionMatchingTraceStatement`, applied
to the chosen vectors in step 1 of the proof. (Section B.1.c of the same source concerns strong
multiplicity one and the square integrability of a generic representation with a nonvanishing
elliptic character, not this selection.)
