# Centralizers of embedded grades along chart inclusions

Module `Langlands.Endoscopy.Weighted.FacetInclusionCentralizer`.

The module states one single-field assertion, `InclusionCentralizerStatement`, and
proves that `InclusionImageStatement` (module
`Langlands.Endoscopy.Weighted.FacetHeightLawInputs`) follows from it over each of the
two fields. It does not prove `InclusionCentralizerStatement`.

## The statement `InclusionCentralizerStatement`

The binders are those of `InclusionImageStatement` restricted to one field `F`: a
based datum `D` with root sets `R` and `R₀`, a finite residue field `k`, a tame grading
`P` over `F`, a Euclidean space `V` with `e : V ≃ₗ[ℝ] RealCocharacters D`, words `W`,
transports `t : Transport R k` and `t₀ : Transport R₀ k`, rational toral points `v₀`
and `v`, a rational depth `d` and a bound `N`. The hypotheses are

* `WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`;
* `t` and `t₀` are invariant under `e` and have the positions `v₀` and `v`.

For inherited realizations `Y : Inherited t S W v₀ e P` and `Y₀ : Inherited t₀ S W v₀ e P`,
residual groups `Z : Residual t v` and `Z₀ : Residual t₀ v`, full fixers `U : Y.At Z`
and `U₀ : Y₀.At Z₀`, a chart inclusion `i : U.Inclusion U₀` and an element `y` of the
compact `U₀.compact.K`, the statement asserts: if for every depth `d'` and every
`z : t.grade v d'`

```
U₀.action d' y (i.transport.gradeEmbedding v d' z) = i.transport.gradeEmbedding v d' z,
```

that is, `y` fixes every grade of the smaller group embedded into the corresponding
grade of the larger group by extension by zero on the roots outside `R`
(`Transport.Restricts.gradeEmbedding`, module `FacetGradeAction`), then there is
`x : U.compact.K` with `U.gradePerm x = 1` and `i.action d x = U₀.action d y`. So `x`
lies in the grade kernel of the smaller full fixer and acts on the enclosing grade of
depth `d` as `y` does.

## Origin

The statement is derived: it is the single-field input isolated for
`InclusionImageStatement`, and it is not stated in the source. Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales pondérées*,
Ann. Inst. Fourier 59 (2009), §5.3, (6), treats an element of a Levi subgroup at a
point of the building and identifies its action on the graded pieces of the Levi with
its action through the reductive quotient of the enclosing group. The present
statement concerns elements of the enclosing full fixer instead.

The expected argument in good residue characteristic is the following. The full fixer
of `v` in the larger group acts on the grades through its reductive quotient at `v`.
The toral components of the grades span the Lie algebra of the reduced common
maximal torus, and an element of the reductive quotient centralizing that Lie algebra
lies, in good characteristic, in the reduction of the maximal bounded subgroup of the
common torus. A lift `x` in that bounded subgroup lies in the smaller group, fixes
`v`, and acts on the grades of the smaller group by the values of the roots in `R` at
its reduction; these values are trivial because `y` fixes the root components of the
embedded grades. Hence `x` acts trivially on all grades of the smaller group and as
`y` on every enclosing grade.

## The reduction to `InclusionImageStatement`

`jointPerm_range_le_of_centralizer` proves, from `InclusionCentralizerStatement` over
the second field `F'`, that for chart inclusions `i : U.Inclusion U₀` over `F` and
`i' : U'.Inclusion U₀'` over `F'` with the same residual groups `Z` and `Z₀` the range
of `i.jointPerm d` is contained in the range of `i'.jointPerm d`:

1. For `x : U.compact.K`, choose `x₁ : U'.compact.K` with the same reduction in `Z.H`
   (`U'.compact.onto`). Then `U'.gradePerm x₁ = U.gradePerm x`, since both are the
   permutations induced by this reduction.
2. Let `a` and `a'` be the reductions of `i.map x` and `i'.map x₁` in `Z₀.H`, and
   choose `y : U₀'.compact.K` with reduction `a'⁻¹ * a`. By
   `Inherited.At.Inclusion.embed_action` over both fields, with the restrictions of
   coordinates supplied by `subsystemLatticeStatement` (module
   `FacetSubsystemLatticeProof`), `a` and `a'` agree on every embedded grade: both
   send the embedding of `z` to the embedding of the common image of `z` under the
   reduction of `x`. The two grade embeddings are the same function, since extension
   by zero depends only on the inclusion of root sets. So `y` fixes every embedded
   grade.
3. `InclusionCentralizerStatement` over `F'` applied to `i'` and `y` gives
   `x₂ : U'.compact.K` with `U'.gradePerm x₂ = 1` and `i'.action d x₂` equal to the
   permutation induced by `a'⁻¹ * a`. Then `x₁ * x₂` has the joint permutation
   `(U.gradePerm x, i.action d x)`.

`inclusionImage_of_centralizer` applies this inclusion in both directions, once with
the statement over `F'` and once, with the roles of the fields exchanged, with the
statement over `F`, and concludes by antisymmetry.
