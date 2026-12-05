# Harish-Chandra's Theorem 4.4 for distributions invariant under a large subgroup of units

The module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityStatement`
states, as the proposition
`Langlands.HarmonicAnalysis.LieAlgebraSubgroupFourierRegularityStatement.{u, v}`, the local
summability clause of Harish-Chandra's Theorem 4.4 for distributions on a finite-dimensional
semisimple algebra `A` over a nonarchimedean local field of characteristic zero that are
invariant under conjugation by an open subgroup `Γ` of finite index in `Aˣ` containing the
commutator subgroup of `Aˣ`. The statement is **not** proved here. The module also proves that
the statement implies its case `Γ = Aˣ`, the Library's `LieAlgebraFourierRegularityStatement`.

## Statement

`LieAlgebraSubgroupFourierRegularityStatement.{u, v}` has the binders of
`LieAlgebraFourierRegularityStatement.{u, v}` (module
`Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityStatement`) and one more,
a subgroup of units. It quantifies over

- a field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]`: a nonarchimedean local field of characteristic
  zero;
- `A : Type v` with `[Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]`: a
  finite-dimensional semisimple associative `F`-algebra with its module topology and Borel
  σ-algebra; its topological ring structure is `IsModuleTopology.isTopologicalRing`, bound with
  `haveI` inside the statement;
- `Γ : Subgroup Aˣ` with `IsOpen (Γ : Set Aˣ)`, `Γ.FiniteIndex` and `commutator Aˣ ≤ Γ`:
  an open subgroup of finite index containing the commutator subgroup `[Aˣ, Aˣ]`. The topology
  on `Aˣ` is Mathlib's topology on the units of a topological monoid (the topology induced by
  `u ↦ (u, u⁻¹)` into `A × Aᵐᵒᵖ`);
- `ψ : UnitaryAdditiveCharacter F`, a nontrivial continuous unitary character;
- `B : LinearMap.BilinForm F A` with `hB : IsInvariantPairing B`: symmetric, nondegenerate and
  invariant under conjugation by `Aˣ`;
- `μ : AdditiveHaarMeasure A`;
- a compact `ω ⊆ A` and `T ∈ subgroupInvariantSupportedIn Γ ω`: `T` is invariant under
  conjugation by every element of `Γ` and supported in the closure of `⋃_{u ∈ Aˣ} u ω u⁻¹`, the
  saturation under the whole unit group (module
  `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution`).

The claim: there is `Θ : A → ℂ` with `LocallyIntegrable Θ μ.measure` and

`distributionFourier ψ hB.isSymm hB.nondegenerate μ T f = ∫ X, Θ X * f X ∂μ.measure`

for every Schwartz–Bruhat function `f`, where the left side is `T(f̂)` with
`f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)`.

The hypotheses that `Γ` is open and of finite index are not needed for the derivation from
Harish-Chandra's theorem below, which uses only `[Aˣ, Aˣ] ≤ Γ`; with them the statement is
weaker. They hold for the subgroups to which the statement is applied: for a semisimple element
`s` of `GL_n(F)` and an open subgroup `N` of finite index in `Fˣ`, the units of the centralizer
algebra `S` of `s` whose determinant lies in `N` form an open subgroup of finite index in `Sˣ`
that contains `[Sˣ, Sˣ]`, since the determinant is a continuous homomorphism to the abelian
group `Fˣ`.

## Consequence proved in the module

`LieAlgebraSubgroupFourierRegularityStatement.lieAlgebraFourierRegularity`: the statement implies
`LieAlgebraFourierRegularityStatement.{u, v}`, by taking `Γ = ⊤` (open, of index one, containing
every commutator) and `invariantSupportedIn_le_subgroupInvariantSupportedIn`.

## Source and derivation

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15).

- Introduction, printed pp. 1–2 (PDF pp. 16–17): `G` the group of rational points of a connected
  reductive group over a p-adic field of characteristic zero, `g` its Lie algebra with the
  adjoint action; `J`, `ω^G`, `J(ω)`; a symmetric nondegenerate `G`-invariant bilinear form `B`
  on `g`, a character `χ ≠ 1` of the field, a Haar measure `dX`,
  `f̂(Y) = ∫ χ(B(Y, X)) f(X) dX` and `T̂(f) = T(f̂)`.
- Theorem 4.4 (Theorem 3 of the original), printed p. 2 and printed p. 31 (PDF pp. 17 and 46):
  for compact `ω ⊆ g` and `T ∈ J(ω)` there is a locally summable function on `g` representing
  `T̂`. This statement is clause (1) with the local summability, as in
  `LieAlgebraFourierRegularityStatement`.

The statement is Theorem 4.4 for the connected reductive group `G' = SL₁(A) × Z(A)ˣ` over `F`:
the product of the groups of reduced norm one of the simple factors `A_i` of `A` (central simple
over finite extensions `F_i` of `F`) and of the Weil restrictions of `GL₁` from the `F_i`. As
`F` has characteristic zero, its Lie algebra is identified with `A`, the direct sum of the reduced-trace-zero part and the centre `Z(A)`, and
`G'(F)` acts on it by conjugation through `SL₁(A)(F)`, the centre acting trivially.

1. Over a local field `SL₁(A)(F) = [Aˣ, Aˣ]`: for a division algebra `D` this is the theorem of
   Nakayama and Matsushima, `SL₁(D) = [Dˣ, Dˣ]`, and for `M_m(D)` it follows with the Dieudonné
   determinant (Platonov and Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press,
   1994, source ID `platonov-rapinchuk-1994-algebraic-groups-number-theory`, §1.4.3, printed
   pp. 30–31, and §1.5.2, printed pp. 39–40). Hence a `Γ`-invariant distribution is
   `G'(F)`-invariant.
2. The image `SL₁(A)(F) · Z(A)ˣ` of `G'(F)` in `Aˣ` has finite index: through the reduced norm,
   which maps each `A_iˣ` onto `F_iˣ` (Platonov and Rapinchuk, §1.4.3), the quotient is
   `∏ F_iˣ / (F_iˣ)^{d_i}` with `d_i` the degree of `A_i`, finite because the `F_i` are local
   fields of characteristic zero. With coset representatives `u_1, …, u_r`, the saturation
   `⋃_{u ∈ Aˣ} u ω u⁻¹` is the `G'(F)`-saturation of the compact set
   `ω' = ⋃_j u_j ω u_j⁻¹`. So `T` lies in `J(ω')` for `G'`.
3. `B` is invariant under `Aˣ`, so under `G'(F)`; it is symmetric and nondegenerate. Theorem 4.4
   for `G'`, `B`, `ψ` and `μ` gives the function `Θ`.

The Library's `LieAlgebraFourierRegularityStatement` is the case `Γ = Aˣ`, Theorem 4.4 for
`GL₁(A)`. The present statement is what semisimple descent produces for the open subgroups
`det⁻¹(N)` of `GL_n(F)`, whose characters are invariant under conjugation by `det⁻¹(N)` only:
near a semisimple element `s` the descended distribution on the centralizer algebra `S` of `s`
is invariant under the units of `S` with determinant in `N`. (Harish-Chandra 1999 proves
Theorem 16.3, printed p. 75, in §§18–21, printed pp. 76–86, by this descent to the centralizer
of a semisimple element, followed by Theorem 4.4 on its Lie algebra.)

## Not stated here

Clauses (2) and (3) of Theorem 4.4, Howe's finiteness theorem, and anything in positive
characteristic.
