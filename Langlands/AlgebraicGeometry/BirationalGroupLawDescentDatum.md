# The descent datum on a solution obtained from the uniqueness of solutions

The module `Langlands.AlgebraicGeometry.BirationalGroupLawDescentDatum` constructs, from the
uniqueness of solutions of birational group laws, a Čech descent datum
(`Langlands.GroupScheme.Descent.Datum`, module `Langlands.GroupScheme.Descent.Data`) on the
group of a solution obtained after base change. This is the step of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §6.5, proof of Corollary 2, printed pp. 157–158 (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is PDF page `p + 7`), which
extends the canonical descent datum of `U ⊗_R R'` to a descent datum on the solution `G'` using
uniqueness of solutions over `R' ⊗_R R'` and the cocycle condition by the same argument over the
triple tensor product. The module is internal and works over an arbitrary morphism
`p : S' ⟶ S`; no flatness is needed here.

## Comparisons of base changes

For `t : B ⟶ S`, the scheme `X ×_S B` is `pullback f t`. `pullbackCmp f t t' r hr` is the
comparison `X ×_S B' ⟶ X ×_S B` induced by `r : B' ⟶ B` with `r ≫ t = t'`; it lies over `X`
(`pullbackCmp_fst`) and over `r` (`pullbackCmp_snd`), it is cartesian over `r`
(`isPullback_pullbackCmp`, by cancellation of pullback squares, `IsPullback.of_right`), and
comparisons compose (`pullbackCmp_comp`).

## The setting

In namespace `DescentDatumConstruction`, with the Library's double and triple overlaps
`Overlap p` and `Triple p` and their projections:

- `h₀` is the square `X ×_S S'` over `p`, `m'` the base-changed law
  `m.baseChange (h₀ p)` of `Langlands.AlgebraicGeometry.BirationalGroupLawBaseChange`;
- `t₂ = fst p ≫ p` and `t₃ = p1 p ≫ p` are the maps of the overlaps to `S`;
- `H₁`, `H₂` present `X ×_S Overlap p` as base changes of `X ×_S S'` along the two projections,
  `K₁`, `K₂`, `K₃` present `X ×_S Triple p` along the three coordinates, and `L₁₂`, `L₂₃`, `L₁₃`
  present it as base changes of `X ×_S Overlap p` along `p12`, `p23`, `p13`.

A solution `σ` of `m'` is assumed to have domain the preimage of an open `X₀` of `X`
(hypothesis `hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀`). Then all base changes of `σ` to the
double and triple overlap have domain the preimage of `X₀` (`domain_eq_of_cmp`,
`domain_eq_of_cmp₂`, `domK`, `domHL`).

## The overlap isomorphism

Let `hU` be `BirationalGroupLawSolutionUniquenessStatement` (BLR 5.1/3) and let `f` be smooth,
separated, locally of finite type, quasi-compact and surjective, so that the base change of `f`
to each overlap satisfies the hypotheses of `hU`.

- `σ₂` is the base change of `σ` along the second projection, transferred
  (`Solution.transfer`) to the law obtained by base change along the first projection; the two
  laws have the same domain and multiplication by `baseChangeDomain_baseChange_eq` and
  `baseChangeMul_baseChange_eq`. `τ₃` is the analogue for the third coordinate of the triple
  overlap.
- `overlap_existsUnique` and `triple_existsUnique` apply `hU` over `Overlap p` and `Triple p`.
- `overlapIso σ : OverlapIso p σ.group` is the unique isomorphism of group schemes from the
  pullback of `σ.group` along the first projection to its pullback along the second which agrees
  with the embeddings (`overlapIso_agrees`).

## The cocycle condition

`agrees12`, `agrees23` and `agrees13` show that the pullbacks `iso12`, `iso23`, `iso13` of the
overlap isomorphism to the triple overlap agree with the embeddings of the base changes of `σ`
along the corresponding coordinates. Each pulled-back isomorphism is, by definition, a
comparison `pullbackComparison`, the base change of the overlap isomorphism along `p12`, `p23`
or `p13`, and another comparison; these agree by `agrees_pullbackComparison`,
`Agrees.baseChange` and `overlapIso_agrees`, and are composed with `Agrees.symm` and
`Agrees.trans`, all domains being the preimage of `X₀`.

`cocycle`: `iso12 ≪≫ iso23` and `iso13` both agree with the embeddings of the base changes of
`σ` along the first and third coordinates, so they are equal by `triple_existsUnique`; this is
the Library's `Cocycle`.

`descentDatum σ hσ : Datum p σ.group` has overlap isomorphism `overlapIso σ` and this cocycle.
By construction its overlap isomorphism agrees with the embeddings, which is the compatibility
with the canonical descent datum of `X₀ ×_S S'` used in
`Langlands.AlgebraicGeometry.BirationalGroupLawSolutionDescent`.
