# Standard geometric gradings in good residue characteristic from the pieces

The module `Langlands.Endoscopy.Weighted.FacetGeometricAssemblyProof` proves
`Facet.geometricAssemblyGood : Facet.GeometricAssemblyGoodStatement`
(the statement is in `Langlands.Endoscopy.Weighted.FacetSplitSubsystem`). The statement is an
implication. From

- the split model in good residue characteristic (`Facet.SplitModelGoodStatement`),
- the integral comparison (`Facet.SplitRealizationStatement`),
- the tame generation of the transport data (`Facet.TransportGenerationStatement`),
- the rigidity of split coordinates (`Facet.SplitRigidityStatement`) and
- the eigenspace description of the grades (`Facet.RootsGradeStatement`)

it derives `Facet.StandardGeometricGradingStatement`
(`Langlands.Endoscopy.Weighted.FacetTameDescentModel`). Given a chart normalized by words `w`
that realizes transport data `t` at a position `v` with tame root values, under
`WaldspurgerGood N p` and `rank X ≤ N`, that statement asks for a standard geometric cyclic
grading `Γ : GeometricGrading t v w` (`Langlands.Endoscopy.Weighted.FacetGeometricGrading`).
The theorem uses the five propositions only as hypotheses. This module does not prove any of
them.

The construction follows the proof of Theorem 4.1.1 of J. Fintzen, *On the Moy–Prasad
filtration*, J. Eur. Math. Soc. 23 (2021), 4009–4063 (pp. 4048–4050). The grading
automorphism `θ` is the product of a based root-datum automorphism lifted to the split group
and an inner automorphism. Its order is checked on the torus and on the root vectors, and the
grades are its eigenspaces. `FacetGeometricPieces.md` describes how the five propositions
divide this argument.

Throughout, `k̄ = AlgebraicClosure k`, `S : SplitChart R k` is a split chart, `G_k̄` is the base
change of `S.G`, and `Residues R k = ToralPoint D k̄ × (R → k̄)` are the graded coordinates.
`S.autPoints α` and `S.autLie α` are the actions of an automorphism `α` of `G_k̄` on
geometric points and on the geometric Lie algebra. `S.point h` is the geometric point of a
torus point `h` and `S.expand z` is the coordinate vector of `z`.

## The construction in the proof of `geometricAssemblyGood`

1. **Split coordinates.** The split model gives a split chart `S` that is normalized by `w`,
   rational over `k` and of geometric split rank at most `rank X`. These supply the fields
   `S`, `norm`, `rational` and `rank`. The integral comparison then shows that `S` realizes `t`
   at `v` (`SplitChart.Realizes`).
2. **Tame generation.** The tame generation statement gives inertia operators `τ₀` and `τ₁`,
   an integer `m > 0` invertible in `k` and a primitive `m`-th root of unity `ζ`, with the
   relations listed in `Facet.TransportGenerationStatement`.
3. **The automorphisms.** By the realization at `τ₀` there are `ϑ₀` and `g₀` such that
   `θ = lift ϑ₀ ∘ Ad g₀` moves the torus points through the weight `t.weight τ₀` and acts on
   coordinates by `t.act v τ₀`. By the realization at the Frobenius operator there are `ϑ_F`
   and `g_F` such that `φ = lift ϑ_F ∘ Ad g_F` does the same for the Frobenius operator.
   `ϑ_F` has finite order. The fields `twist`, `twistOrder` and `conj` are `ϑ_F`, its
   finiteness and `g_F`.
4. **Order.** Since `t.weight τ₀ ^ m = 1` and `(t.act v τ₀)^[m] = id`, the automorphism `θ ^ m`
   fixes every torus point and every coordinate vector, so `θ ^ m = 1` by rigidity
   (`SplitChart.pow_eq_one_of_iterate`).
5. **Fixed group.** The fixed subgroup functor of `θ` has a closed representative
   `j : C → G_k̄` (`Langlands.GroupScheme.endomorphismFixedSubgroup_isClosedRepresentable`).
   It is the fixed subgroup of the action of the `m`-th roots of unity through `θ`
   (`Langlands.GroupScheme.FiniteOrderAction.rootsAction_fixedSubgroup`). `C` is smooth because `m` is invertible
   (`Langlands.GroupScheme.finiteOrderFixedReductive`), and it is affine because it is a closed
   subscheme of the affine `G_k̄`.
6. **Grades.** The grading root of unity is `ζ⁻¹`. By `RootsGradeStatement`, the coordinate
   vector of `z` lies in the grade `n` exactly when `t.act v τ₀ z = ζ⁻¹ ^ n • z`
   (`SplitChart.symm_expand_mem_grade_iff`). When `d * m = n`, the criterion
   `Facet.Transport.mem_geometricGrade_iff_act_eq` (module
   `Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion`) identifies the latter condition
   with `z ∈ t.geometricGrade v d`.
7. **Support.** A nonzero `z ∈ t.geometricGrade v d` has `d * m ∈ ℤ`. This is
   `Facet.Transport.exists_mul_eq_of_mem_geometricGrade`, applied to `τ₁`, which acts
   trivially and whose multipliers detect the depths outside `m⁻¹ ℤ`.
8. **Torus.** Let `w'` be a linear form invariant under the inertia weights. Since `θ` moves
   torus points through `t.weight τ₀`, it fixes the cocharacter of `w'`
   (`SplitChart.cocharacterHom_comp_of_torus`). That cocharacter therefore factors through
   `C`, and its weight spaces on the coordinates are cut out by the values of `w'` on the roots
   (`SplitChart.exists_fixed_cocharacter_of_torus`, using
   `SplitChart.mem_weightSpace_cocharacter_iff`).
9. **Frobenius on the Lie algebra.** Since `S` is rational, `Frob • S.expand z` is the
   coordinate vector of the coordinatewise Frobenius image of `z`
   (`SplitChart.smul_expand`). The realization at the Frobenius operator together with
   `Facet.Transport.frobenius_eq_act` then gives `frobeniusLie`.
10. **Frobenius on points.** Let `c = σθσ⁻¹` be the Galois conjugate of `θ` by the arithmetic
    Frobenius `σ` (`GeometricAut.galoisConjAut`, module
    `Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms`). The relation
    `φ ∘ c = θ ^ q ∘ φ` (`SplitChart.mul_eq_pow_mul`) gives `frobeniusPoints` on rewriting
    `σ (θ x) = c (σ x)` (`SplitChart.autPoints_galoisConjAut`). The relation follows from
    rigidity after checking it in two halves:
    - on torus points (`SplitChart.autPoints_mul_conj_point`), from the weight relation
      `t.weight F ∘ t.weight τ₀ = t.weight τ₀ ^ q ∘ t.weight F` of tame generation;
    - on coordinate vectors (`SplitChart.autLie_mul_conj_expand`), from the Frobenius
      relation of tame generation, read through `Facet.Transport.frobenius_eq_act`. Here
      `c` acts on coordinates through `σ ∘ t.act v τ₀ ∘ σ⁻¹`
      (`SplitChart.autLie_galoisConjAut_expand`).
11. **Standardness.** `θ` moves torus points through `t.weight τ₀`, where `τ₀` has trivial
    Galois part (`InertiaTorus`). On a torus point `h`, `φ ∘ Frob` is the realization at the
    Frobenius operator applied to the Galois image of `h` (`SplitChart.smul_point`). Character
    values transform by `SplitChart.characterValue_torusGalois`, which gives `FrobeniusTorus`.

## Auxiliary results (namespace `Facet.SplitChart`)

- `autPoints_lift_mul_innerAut`, `autLie_lift_mul_innerAut`: the automorphism
  `lift ϑ * innerAut g` acts as `x ↦ lift ϑ (g x g⁻¹)` on points and as `lift ϑ ∘ Ad g` on
  the Lie algebra. This is the form used in `SplitChart.Realizes`.
- `autPoints_iterate_point`, `autLie_iterate_expand`: iterates of an automorphism that moves
  torus points through `e` and acts on coordinates through `f` do so through the powers of `e`
  and the iterates of `f`.
- `eq_of_autPoints_autLie`: two automorphisms that agree on torus points and on coordinate
  vectors are equal (from `SplitRigidityStatement`).
- `pow_eq_one_of_iterate`: the order bound of step 4.
- `cocharacterHom_comp_of_torus`, `exists_fixed_cocharacter_of_torus`: step 8. The first is
  checked on `k̄`-points of `G_m`, using `hom_ext_rationalPoints` (the multiplicative group is
  smooth, hence reduced).
- `symm_expand_mem_grade_iff`: step 6.
- `expand_eq_smul_expand`, `autLie_galoisConjAut_expand`, `autLie_pow_mul_expand`,
  `autPoints_mul_conj_point`, `autLie_mul_conj_expand`, `mul_eq_pow_mul`: step 10.

The lemmas of step 10 are stated for an arbitrary automorphism `c` with the two properties of
the Galois conjugate. The main theorem applies them with `c = galoisConjAut S.G σ θ`.
Instantiating `autLie_mul` directly at the Galois conjugate exceeds the kernel's
deterministic time limit, and this formulation avoids it.

## Assembly from the unrestricted split model

The corollary `Facet.geometricAssembly` proves `Facet.GeometricAssemblyStatement`
from `Langlands.Endoscopy.Weighted.FacetGeometricPieces`. Its first premise,
`SplitModelStatement`, supplies a split chart for every normalized chart without
any restriction on the residue characteristic. In particular it supplies one
under the hypotheses of `SplitModelGoodStatement`. The proof applies
`geometricAssembly_of_good` from `Langlands.Endoscopy.Weighted.FacetSplitSubsystem`
to `geometricAssemblyGood`. This changes only the first premise. The conclusion
still assumes good residue characteristic.

## Dependencies

The proof imports `FacetSplitSubsystem` (the statement and the pieces),
`FacetSplitAutomorphisms` (functoriality of `autPoints` and `autLie`, inner automorphisms and
Galois conjugation), `FacetTransportGradeCriterion` (the grade and support criteria),
`FacetSplitCocharacterWeights` (cocharacters of invariant linear forms and their weight
spaces), `Langlands.GroupScheme.FiniteOrderFixedReductiveProof`,
`Langlands.GroupScheme.SchemeActionRationalPoints` and
`Langlands.GroupScheme.EndomorphismFixedSubgroup`.
