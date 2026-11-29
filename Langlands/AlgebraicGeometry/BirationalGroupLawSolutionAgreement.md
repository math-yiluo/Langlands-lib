# Isomorphisms of solutions which agree with the embeddings

The module `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionAgreement` provides the
bookkeeping for comparing solutions (`BirationalGroupLaw.Solution`) of birational group laws on a
fixed scheme `f : X ⟶ S`, in one universe `u`.

## Transfer and agreement

- `Solution.transfer`: a solution of a law `m₁` is a solution of a law `m₂` on the same `f`
  whenever `m₂.domain ≤ m₁.domain` and `m₂.mul` is the restriction of `m₁.mul`. The group,
  domain and embedding are unchanged; only `mul_eq` is reproved, by restricting test points.
- `Solution.Agrees σ τ e`: for solutions `σ` and `τ` of possibly different laws on `f` and an
  isomorphism of group schemes `e : σ.group ≅ τ.group`, the condition that
  `x ≫ σ.embedding ≫ e = y ≫ τ.embedding` for all test points `x` of `σ.domain` and `y` of
  `τ.domain` with the same image in `X`. For two solutions of the same law this is the
  condition in `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionUniquenessStatement`.
- `Agrees.symm`: the inverse of an agreeing isomorphism agrees (no condition on the domains).
- `Agrees.trans`: if `e` agrees for `σ, τ`, `e'` agrees for `τ, υ`, and
  `σ.domain ≤ τ.domain`, then `e ≪≫ e'` agrees for `σ, υ`.

## Base change

For a cartesian square `h : IsPullback a f' f g`:

- `baseChange_map_left_fst`, `baseChange_map_left_snd`: the scheme morphism underlying the
  base change of a group-scheme homomorphism, followed by the projections of the pullback.
- `Agrees.baseChange`: if `e` agrees for `σ, τ`, then
  `(GroupScheme.baseChange g).mapIso e` agrees for `σ.baseChange h, τ.baseChange h`.
- `agrees_pullbackComparison`: for squares `h₁` over `g₁`, `h₂` over `g₂` and `h₃` over
  `g₃ = g₂ ≫ g₁` with `a₂ ≫ a₁ = a₃`, the Library's comparison
  `Langlands.GroupScheme.Descent.pullbackComparison` between the iterated and the direct base
  change of `σ.group` agrees for `(σ.baseChange h₁).baseChange h₂` and `σ.baseChange h₃`.

These are checked on the two components of morphisms into a pullback: in the group, by the
agreement hypothesis (or by `pullbackComparison_hom_fst`) after mapping the test points to the
original domains, and over the base, because all morphisms involved are morphisms over the base.

## Iterated base changes of a law

For squares `h₁ : IsPullback a₁ f'' f' g₁` and `h₂ : IsPullback a₂ f'' f' g₂` over the same
`f''` with `a₁ ≫ a = a₂ ≫ a`, `prodMap_comp_eq` identifies the two comparisons of products, and
`baseChangeDomain_baseChange_eq` and `baseChangeMul_baseChange_eq` show that the iterated base
changes `(m.baseChange h).baseChange h₁` and `(m.baseChange h).baseChange h₂` have the same
domain and the same multiplication. Thus `Solution.transfer` turns a solution of one into a
solution of the other.

## Provenance

This is an internal construction supporting the use of uniqueness of solutions (Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §5.1 Proposition 3, printed pp. 113–114) over
`R' ⊗_R R'` and `R' ⊗_R R' ⊗_R R'` in the proof of §6.5 Corollary 2, printed pp. 157–158
(literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is PDF page
`p + 7`).
