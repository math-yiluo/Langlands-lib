# Proof of Bertini's theorem over an infinite field in ample-bundle form

The module `Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionProof` proves
the proposition `Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement.{u}`
by the theorem `Langlands.AlgebraicGeometry.Picard.infiniteFieldBertiniSmoothSection`.

Let `k` be an infinite field, `p : X ⟶ Spec k` smooth of relative dimension `d + 1` and
proper, and `L` an ample line bundle on `X`. Then there are `n ≥ 1`, a global section `s` of
`L^{⊗n}` and a closed immersion `j : Y ⟶ X` whose image is the vanishing locus of `s` (the
complement of the generation open `L.sectionOpen s`) such that `j ≫ p` is smooth of relative
dimension `d`. The theorem's kernel axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

Lean applies the geometric reduction to the two algebraic theorems below.

- `Langlands.AlgebraicGeometry.Picard.infiniteFieldBertiniSmoothSectionReduction` (module
  `Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionReduction`) proves
  `InfiniteFieldBertiniSmoothSectionReductionStatement.{u}`. The target statement at
  universe `u` follows from `Langlands.RingTheory.HypersurfaceJacobianSmoothStatement.{u, u}`
  and `Langlands.RingTheory.JetGeneratingGeneralSectionStatement.{u, u}`.
- `Langlands.RingTheory.HypersurfaceJacobianSmooth.hypersurfaceJacobianSmooth` (module
  `Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothProof`) proves the Jacobian criterion
  for a hypersurface, `HypersurfaceJacobianSmoothStatement.{u, v}`. If `A` is a standard smooth
  `R`-algebra of relative dimension `n + 1`, `h` lies in a prime `q` of `A` and `1 ⊗ dh` is
  nonzero in `κ(q) ⊗_A Ω_{A/R}`, then `A_g / (h)` is standard smooth of relative dimension `n`
  over `R` for some `g ∉ q`.
- `Langlands.RingTheory.jetGeneratingGeneralSection` (module
  `Langlands.RingTheory.Smooth.JetGeneratingGeneralSectionProof`) proves
  `JetGeneratingGeneralSectionStatement.{u, v}`. If `A` is standard smooth of relative
  dimension `n` over a field `k` and the jets `(f_j, df_j)` of `f_1, …, f_r ∈ A` span
  `A × Ω_{A/k}` as an `A`-module, there is a nonzero polynomial `P` over `k` in `r` variables
  such that for every `v ∈ k^r` with `P(v) ≠ 0` the element `1 ⊗ dh` of `κ(q) ⊗_A Ω_{A/k}`,
  where `h = ∑ v_j f_j`, is nonzero at every prime `q` of `A` containing `h`.

The reduction uses the two algebraic theorems at universes `{u, u}`. Ampleness supplies the
quasi-compactness and quasi-separatedness needed for the finite cover and denominator clearing.
The proof takes finitely many standard smooth affine charts of relative dimension `d + 1`,
each the generation open of a section `b_i` of one power `M` of `L`. Clearing denominators
gives finitely many global sections `τ_j` of `M` whose ratios to `b_i` on the `i`-th chart
contain `1` and generators of the chart's ring of functions, so their jets span. The jet
theorem gives a nonzero polynomial on each chart. Since `k` is infinite, some `v ∈ k^r`
avoids the zeros of their product, and `s = ∑ v_j τ_j` is the section. At each zero of `s`
the differential of the local equation is nonzero in the cotangent module tensored with the
residue field. The Jacobian criterion gives a smooth principal quotient of relative dimension
`d` near that point. Because the quotient is reduced, the local equation defines the reduced
closed subscheme there. [Geometric reduction](InfiniteFieldBertiniSmoothSectionReduction.md)

## Sources

The Stacks Project, Lemma 33.47.3 (tag 0FD6) in Section 33.47 "Bertini theorems" (tag 0FD4),
registered as the folder source `stacks-bertini-theorems-0g4c-0fd4-2026-11-09` (folder SHA256
`e17ba0a9e4db3205081152068e5878fe9c6018aa8270d4ceb0a6584fc1814281`; file
`Stacks Project - Section 33.47 Bertini theorems (Tag 0FD4).html`, SHA256
`e52f66ceff0b27f99f662264e4b3afc8d23a6f9efcbc8d8ab123eabd9c3765b1`). The lemma proves that for
`X` smooth over `k` and sections of `𝓛` that generate it and define an immersion into
projective space, the zero scheme of a general section is smooth. Its proof bounds the
dimension of the nonsmooth locus of the projection of the universal zero scheme to the parameter
space. In Lean, spanning jets on affine charts supplies the first-order condition, and the jet
theorem bounds the bad parameters by transcendence degree.

J. S. Milne, *Jacobian varieties*, registered as `milne-jacobian-varieties-1986-author-2021`
(SHA256 `36c3f09c7462dbbd4ae1f8b81a02bd9ff84f03c5a346351d7d5d78fc3f173486`), uses Bertini
in the proof of Theorem 10.1 (PDF p. 34) to obtain a dense open set of hyperplanes with smooth,
connected sections over the algebraic closure. Since `k` is infinite, that open contains a
hyperplane defined over `k`. Choosing `v` over `k` outside the zeros of the product of the chart
polynomials is the affine parameter version of this choice.
