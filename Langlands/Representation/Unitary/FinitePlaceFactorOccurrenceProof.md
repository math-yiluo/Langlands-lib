# Occurrence of an irreducible admissible representation of `G(F_v)`: proof

The module `Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof` proves
`Langlands.FinitePlaceFactorOccurrenceStatement` as the theorem
`Langlands.finitePlaceFactorOccurrence`, with the universe parameters `uF`, `uA` and `uE` of the
number field, the group `A` and the Hilbert space left free. It adds no hypothesis. The
instance binder `TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))` of the statement is
not used.

The proof does not use the type I property of `G(F_v)` mentioned on the statement's page.
Instead it applies the abstract theorem
`Langlands.UnitaryOccurrence.exists_admissible_occurrence`
(module `Langlands.Representation.Unitary.FixedVectorOccurrence`) to the group of rational
points of the base change of `G` to `F_v`. Its three inputs about that group come from the
Library: compact open subgroups form a neighbourhood basis of `1`, uniform admissibility, and
the admissibility of irreducible smooth representations.

## Transport lemmas

In the namespace `Langlands.UnitaryOccurrence`:

- `isIrreducible_comp`: for a group isomorphism `f : H₁ ≃* H₂` and an irreducible
  representation `ρ` of `H₂`, the representation `ρ ∘ f` of `H₁` is irreducible. The
  subrepresentations of `ρ ∘ f` and of `ρ` are the same subspaces, which gives an order
  isomorphism of their lattices.
- `isAdmissible_comp`: for an isomorphism of topological groups `f : H₁ ≃ₜ* H₂` and an
  admissible representation `ρ` of `H₂`, the representation `ρ ∘ f` is admissible. Open
  subgroups correspond under `f` (`OpenSubgroup.comap`). The fixed vectors of `ρ ∘ f` under
  `K` are the fixed vectors of `ρ` under `f(K)`, the preimage of `K` under `f⁻¹`.

## Proof of the theorem

Let `F`, `G`, `v`, `A`, `E`, `π`, `incl` and the four hypotheses be as in the statement.

1. **The local group.** With the valuative relation and local-field structure on `F_v`
   (`Langlands.Global.FiniteCompletion.valuativeRel`,
   `Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField`), the base change
   `G_v = FinitePlaceGroupPoints.baseChangedGroup F G v` is connected reductive
   (`FinitePlaceGroupPoints.baseChanged_isConnectedReductive`). Hence it is affine; it is
   locally of finite type as a pullback of `G`. Let `R` be its group of rational points with the
   topology `rationalPointTopology`, a topological group by `rationalPoint_isTopologicalGroup`.
   `FinitePlaceGroupPoints.baseChangeContinuousMulEquiv F G v` is an isomorphism of
   topological groups `e : R ≃ₜ* PlaceGroupPoints F G (.inr v)`.
2. **The three inputs on `R`.**
   - `h1`: `R` is locally profinite (`Langlands.BruhatTits.rationalPoint_isLocallyProfinite`),
     so by van Dantzig's theorem (`Langlands.Topology.LocallyProfiniteProof.vanDantzig`) every
     neighbourhood of `1` contains a compact open subgroup.
   - `h2`: the first component of `Langlands.CuspidalSupport.uniformAdmissibilityStatements`
     (uniform admissibility, Renard VI.2.3) bounds `dim V^K`, uniformly over irreducible smooth
     representations, for every compact open subgroup `K` of `R`. It is applied to
     `SmoothRep.of σ hσ`.
   - `h3`: `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` (Renard VI.2.2)
     says every irreducible smooth representation of `R` is admissible.
3. **The unitary representation and the commuting operators.** Put
   `π₁ = π ∘ incl ∘ e : R →* (E →L[ℂ] E)`. It preserves inner products, and its orbit maps are
   continuous (hypothesis 2 composed with `e`). Let `C` be the set of operators `π c` with
   `c ∈ A` commuting with every `incl y'`. Each `π c` commutes with every `π₁ g`. `C` is closed
   under adjoints: `(π c)* = π c⁻¹` by unitarity (`inner_map_left`), and `c⁻¹` also commutes
   with the image of `incl`.
4. **Irreducibility.** A closed subspace `Q` invariant under every `π₁ g` and every element of
   `C` is invariant under every `π a`. By hypothesis 3, `a = incl y * c` with `c` commuting with
   the image of `incl`, so `π a x = π₁ (e⁻¹ y) (π c x) ∈ Q` for `x ∈ Q`. Hypothesis 4 then gives
   `Q = ⊥` or `Q = ⊤`.
5. **Conclusion.** `exists_admissible_occurrence` gives `V`, an admissible irreducible
   representation `ρ` of `R` on `V`, and a nonzero `j : V →ₗ[ℂ] E` with
   `j (ρ g x) = π₁ g (j x)`. The representation `ρ ∘ e⁻¹` of `G(F_v)` is admissible and
   irreducible (`isAdmissible_comp`, `isIrreducible_comp`), and
   `j (ρ (e⁻¹ y) x) = π (incl (e (e⁻¹ y))) (j x) = π (incl y) (j x)`.

The theorem depends on the standard axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Supporting modules

- `Langlands.Algebra.StandardPolynomial`: the standard polynomial and the staircase lemma.
- `Langlands.Analysis.OperatorAlgebraFiniteOrbit`: on a nonzero Hilbert space, a star algebra of
  operators whose simple modules have uniformly bounded dimension has a nonzero
  finite-dimensional invariant subspace, provided the algebra together with a family of operators
  commuting with it has only the zero and the whole space as closed common invariant subspaces.
- `Langlands.Representation.Unitary.FixedVectorOperatorAlgebra`: Hecke operators on fixed
  vectors and nonzero fixed vectors.
- `Langlands.Representation.Unitary.FixedVectorOccurrence`: the abstract occurrence theorem.
