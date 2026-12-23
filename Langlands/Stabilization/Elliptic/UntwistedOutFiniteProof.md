# Finiteness of the outer automorphisms of an untwisted endoscopic datum: proof

The theorem `Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof.untwistedOutFinite` proves
the published proposition `Langlands.Stabilization.Elliptic.UntwistedOutFiniteStatement`
(module `Langlands.Stabilization.Elliptic.UntwistedOutFinite`). Let `L` be a matrix L-group
whose dual group `Ĝ = L.dual ⊆ GL_n(ℂ)` is Zariski closed and has no nontrivial normal subgroup
of unipotent matrices. Then for every cocycle `a` and every endoscopic datum
`D : EndoscopicDatum L.untwisted a`, the group `D.Out` is finite and `Nat.card D.Out ≤ n ^ n`.

The proof is `outFinite_of_twist_eq_one`, stated for any `L : TwistedMatrixLGroup W` with
`L.twist = 1` and applied to `L.untwisted`. Its steps follow.

## Step A: a finite-order replacement of `s̃`

`exists_finiteOrder_replacement` (`Langlands.Endoscopy.Data.OutFiniteOrder`) applies to the
semisimple element `s̃ = D.s`. It gives `d₀` with `d₀ ^ m = 1`, `m > 0`, such that conjugation
by `d₀` is a combination of conjugations by powers of `s̃`, and every matrix commuting with `d₀`
commutes with `s̃`. On the commutant of `s̃`, conjugation by `d₀` is multiplication by a scalar,
and evaluating at `1` shows the scalar is `1`. So a matrix commutes with `d₀` exactly when it
commutes with `s̃`. Since `s̃ ∈ Ĝ` and the Lie algebra of `Ĝ` is a complex subspace
(`smul_I_mem_lieSubmodule`), conjugation by `d₀` preserves the Lie algebra of `Ĝ`, and hence
the connected group `Ĝ` (`conjLin_mem_of_sum`, `conj_mem_of_conjLin_mem`).

## Step B: a star-stable model

`Ĝ` is polynomially defined (`isPolynomiallyDefined_dual`) and connected. Mostow's theorem
`Langlands.Group.Mostow.exists_conj_star_mem` gives `x₀` such that `G₁ = x₀ Ĝ x₀⁻¹` is stable
under conjugate transpose. `G₁` is the dual group of the matrix L-group `L₁` with group
`G₁ × W`. `L₁` is algebraic, because the entries of `x₀⁻¹ g x₀` are linear in those of `g`
(`eval_bind₁_conj`). So it satisfies `MatrixLGroup.IsReductiveModel`, and
`isConnected_dual_unitary` makes `G₁ ∩ U(n)` connected.

## Step C: a unitary replacement and the matrix core

`d₁ = x₀ d₀ x₀⁻¹` has finite order and normalizes `G₁`. `exists_normalizer_conj_unitary`
(`Langlands.Endoscopy.Data.OutNormalizerUnitary`) gives `b` normalizing `G₁` with `b⁻¹ d₁ b`
unitary. Put `c = b⁻¹ x₀`, so that `g ∈ G₁` exactly when `c⁻¹ g c ∈ Ĝ`. Put `d = c d₀ c⁻¹` and
`s₂ = c s̃ c⁻¹`. Then `d` is unitary of order dividing `m`, normalizes `G₁`, and has the same
commutant as `s₂ ∈ G₁` (`commute_conj_iff`). This is a
`Langlands.Stabilization.Elliptic.OutFiniteTorus.Setting`, and
`Setting.exists_separating_map` gives `Φ : GL_n(ℂ) → (Fin n → Fin n)`.

## Step D: transport and counting

- Conjugation by `c` identifies `Ĝ ∩ Z(s̃)` with `Z = G₁ ∩ Z(s₂)`, by `conj_comm_iff`.
- An element `x ∈ D.aut` satisfies `x s̃ x⁻¹ = z s̃` with `z` central in `Ĝ`. So conjugation by `x`
  preserves commutation with `s̃` on `Ĝ` (`commute_conj_iff_of_mem_aut`), and `c x c⁻¹` lies in
  `G₁` and normalizes `Z`.
- `c⁻¹ G' c` is connected, contains `1` and lies in `{g ∈ Ĝ | s̃ g = g s̃}`. So it lies in the
  connected component of `1` there, which is `D.dual` (`EndoscopicDatum.mem_dual_iff`).
- Hence for `x, y ∈ D.aut` with `Φ (c x c⁻¹) = Φ (c y c⁻¹)`, `x⁻¹ y ∈ D.dual ⊆ D.outKernel`
  (`EndoscopicDatum.dual_le_outKernel`). So `q ↦ Φ (c q̄ c⁻¹)`, for a representative `q̄` of `q`,
  is an injection `D.Out → (Fin n → Fin n)`. This gives finiteness and
  `Nat.card D.Out ≤ n ^ n`.

## Dependencies

- `Langlands.Group.Mostow.SelfAdjoint` (Mostow's theorem) and the modules it imports:
  `Langlands.Group.Mostow.JordanClosure`, `Langlands.Group.Mostow.LieAlgebra`,
  `Langlands.Group.Mostow.NaturalSemisimple`.
- `Langlands.Stabilization.Elliptic.OutFiniteTorus` and
  `Langlands.Stabilization.Elliptic.OutFiniteWeights`.
- `Langlands.Endoscopy.Data.OutProof` and the modules it imports, for finite-order
  replacements, unitary normalizers and connectedness of unitary parts.
