# Standard geometric gradings in good residue characteristic

The module `Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof` proves
`Facet.StandardGeometricGradingStatement` (module
`Langlands.Endoscopy.Weighted.FacetTameDescentModel`) as `Facet.standardGeometricGrading`,
and `Facet.GeometricGradingStatement` (module
`Langlands.Endoscopy.Weighted.FacetGeometricGrading`) as `Facet.geometricGrading`.

## The statements

Let `D` be a based root datum, `W` and `R` sets of roots, `k` a finite field, `F` a
non-archimedean local field with residue field `k`, `C : Chart R P` a chart normalized by
words `w : Words W`, `t : Transport R k` a transport realized by `C`, and `v` a rational
toral point at a position of `t`. Suppose that the residue characteristic `p` of `k` is good
in the sense of `WaldspurgerGood N p` for some `N ≥ rank D.X`, and that `p` divides the
denominator of no root value `v(a)`, `a ∈ R`.

`StandardGeometricGradingStatement` asserts that there is a geometric cyclic
grading `Γ : GeometricGrading t v w` satisfying `Γ.Standard`. Its two fields,
`inertia : Γ.InertiaTorus` and `frobenius : Γ.FrobeniusTorus`, describe how the finite
order automorphism and the twisted Frobenius act on the geometric points of the split
torus through the transport. `GeometricGradingStatement` asks only for the existence
of a grading under the same hypotheses.

The construction of the grading (an automorphism of finite order of the geometric group of a
rational split chart, its fixed subgroup and its eigenspace decomposition of the Lie
algebra) is described in the Markdown of `Langlands.Endoscopy.Weighted.FacetGeometricPieces`
and carried out in `Langlands.Endoscopy.Weighted.FacetGeometricAssemblyProof`.

## The proofs

`standardGeometricGrading` applies `Facet.geometricAssemblyGood` (module
`Langlands.Endoscopy.Weighted.FacetGeometricAssemblyProof`), which proves
`GeometricAssemblyGoodStatement`. The proof supplies the five hypotheses of this
implication as follows.

1. `SplitModelGoodStatement`, as `splitModelGood_of_pieces splitWordModel splitSubsystem
   splitChartRank`. The combination `splitModelGood_of_pieces` is in
   `Langlands.Endoscopy.Weighted.FacetSplitSubsystem`. It turns the word model
   (`splitWordModel`), the subsystem subgroup in good residue characteristic
   (`splitSubsystem`) and the bound on the geometric split rank (`splitChartRank`) into a
   rational split chart `S : SplitChart R k` over `k`, normalized by the words `w`, whose
   geometric group has split rank at most `rank D.X`.
   `splitWordModel` and `splitChartRank` are in
   `Langlands.Endoscopy.Weighted.FacetSplitModelProof`. The theorem `splitSubsystem` is in
   `Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof`.
2. For `SplitRealizationStatement`, `splitRealization` in
   `Langlands.Endoscopy.Weighted.FacetSplitRealizationProof` gives `S.Realizes t v`
   for every rational split chart `S` normalized by the same words `w`, under the
   hypotheses on `C`, `t`, `v` and `N` above.
3. For `TransportGenerationStatement`, `transportGeneration` in
   `Langlands.Endoscopy.Weighted.FacetTransportGenerationProof` applies to a transport realized
   by a chart at a position with tame root values. It gives an inertia operator `τ₀` with
   trivial Galois part, an integer `m > 0` prime to `p` and a primitive `m`-th root of unity
   `ζ`. The actions of `τ₀` on coordinates and weights have order dividing `m`,
   and its multiplier at `n/m` is `ζ ^ n`. Every operator with trivial Galois part acts
   on coordinates as a power of `τ₀` with the same power relation for multipliers at
   depths in `m⁻¹ ℤ`. Frobenius intertwines the action of `τ₀` with its `q`-th power
   on coordinates and weights, where `q` is the cardinality of `k`. A second operator
   `τ₁` with trivial Galois part acts trivially on coordinates. For a depth `s` with
   denominator prime to `p`, `τ₁.multiplier s = 1` implies `s ∈ m⁻¹ ℤ`.
4. The proof of `SplitRigidityStatement` is `splitRigidity` in
   `Langlands.Endoscopy.Weighted.FacetSplitRigidityProof`. An automorphism of the
   geometric group of a split chart is the identity if it fixes every torus point and
   its differential fixes every vector `S.expand z`.
5. The proof of `RootsGradeStatement` is `rootsGrade` in
   `Langlands.Endoscopy.Weighted.FacetRootsGradeProof`. For an automorphism `α` with
   `α ^ m = 1`, `m > 0` and a primitive `m`-th root of unity `ζ`, the grade `n` of the action of the
   `m`-th roots of unity through `α` on the Lie algebra is the eigenspace of the
   differential of `α` for the eigenvalue `ζ ^ n`.

`geometricGrading` applies `standardGeometricGrading` to the same hypotheses and uses
the witness `Γ` to prove `Nonempty (GeometricGrading t v w)`.
