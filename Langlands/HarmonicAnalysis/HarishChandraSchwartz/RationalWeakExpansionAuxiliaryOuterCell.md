# The auxiliary parabolics and the opposite outer radical

Let `F` be a field and `G` a group scheme over `F` that is affine and locally of finite type
over `F` (the standing instances `IsAffineHom` and `LocallyOfFiniteType` of the module; the
auxiliary cocharacter below is defined at this level of generality, and the finite-type
hypothesis is what bounds the integer `N` in its definition). Let `α` and `β` be cocharacters
of a commutative group scheme `T` over `F` (elements of `cocharacterLattice T`), mapped into
`G` by a homomorphism `i`, and write `P(γ) = M(γ)U(γ)` for the dynamic parabolic, the dynamic
centralizer (Levi subgroup) and the dynamic unipotent radical of a cocharacter `γ` of `G`,
taken on the rational points `G(F)` (the abbreviations `parabolic`, `levi` and `radical` of
`Langlands.Plancherel.DynamicOppositeStandardIntertwining`). The auxiliary cocharacter
`aux(α, β) = Nα + β` of `RationalWeakExpansionAuxiliaryParabolics` satisfies, by
`auxiliaryCocharacter_spec`,

- `M(aux(α, β)) = M(α) ∩ M(β)`,
- `P(aux(α, β)) ⊆ P(α)`,
- `U(α) ⊆ U(aux(α, β))`.

The remaining hypotheses are attached to the results that use them: connected reductivity of
`G` with `i` a maximal split torus (marked "(reductive)" below); a nonarchimedean local field
`F` for the opposite outer cell `auxiliary_exists_mul_outer` (which also uses reductivity);
a topology on `F` for the outer test subgroup predicate; and a nonarchimedean local field `F`
with `G` smooth over `F` for the existence of outer test subgroups.

In Waldspurger's setting (`G` connected reductive, `i` a maximal split torus), take `α` the
outer cocharacter, `P(α) = P' = M'U'`, and, for an element `s` with `s·M ⊆ M'`, take `β` a
cocharacter with `P(β) = s·P` (the conjugated inner cocharacter `conjugatedCocharacter` of
`RationalWeakExpansionAuxiliaryParabolics`). Then `P(aux(α, β))` is the parabolic
`P_s = (M' ∩ s·P)U'` and `P(aux(-α, β))` is `P̃_s = (M' ∩ s·P)Ū'`, where `Ū' = U(-α)` is the
opposite radical of `P'` (`auxiliaryParabolic_geometry` and the cocharacters
`cParabolicCocharacter`, `cOppositeParabolicCocharacter` of that module). These are the
parabolics that Waldspurger introduces in V.1, printed pp. 288–289
(`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`), as the targets of the
standard integrals `J_{P_s|s·P}` and `J_{P̃_s|s·P}` in the definition of `c_{P'|P}(s, ω)`
(printed p. 289): under the natural identifications of the source and target spaces with
tensor products of induced representations, for `v ∈ I_P^G E` and `v̌ ∈ I_P^G Ě`,
`c_{P'|P}(s, ω)(v ⊗ v̌) = γ(G|M')⁻¹ [J_{P_s|s·P}(sω)λ(s)v ⊗ J_{P̃_s|s·P}(sω̌)λ(s)v̌]`,
where `λ(s)` is left translation by `s`.

The operator `J_{P̃_s|P_s}` from `P_s` to `P̃_s` is the common-Levi standard intertwining
integral of IV.1 (printed p. 278) applied to this pair of auxiliary parabolics; its domain of
integration is built from the radical `U(aux(-α, β))` of the target, which is the input of the
opposite outer cell below. When `P ⊆ P'` and `s = 1`, one has `P_1 = (M' ∩ P)U' = P`, so this
operator is the contragredient factor `J_{P̃_1|P_1}(ω̌)` of the p. 289 display; the proof of
V.1.1 (4) on printed p. 292 uses its outer form `J_{P̄'|P'}(π̌')`, after identifying
`I_P^G` with `I_{P'}^G I_{M'∩P}^{M'}` by induction in stages. The module proves the
group-theoretic facts used to restrict `J_{P̃_s|P_s}` to `M'` when it is applied to a test
section, and defines the open subgroups (*outer test subgroups*) on which these facts are
applied; small compact ones exist in every neighbourhood of `1`.

Throughout, `ψ₊ = aux(α, β)` and `ψ₋ = aux(-α, β)`, and `γ⁻¹` is the inverse cocharacter
(`Dynamic.inverseCocharacter`). The facts marked "(reductive)" assume that `G` is connected
reductive and that `i` is a maximal split torus; they rest on the sign criteria for relative
roots against auxiliary cocharacters.

## Statements

- `auxiliaryParabolic_le_outer`: `P(aux(α, β)) ⊆ P(α)`, the second clause of
  `auxiliaryCocharacter_spec` on rational points.
- `outerRadical_le_auxiliaryParabolic`: `U(α) ⊆ P(aux(α, β))`, from
  `U(α) ⊆ U(aux(α, β))` and the inclusion of the radical in the parabolic given by
  `decomposition`.
- `eq_one_of_mem_outerParabolic_of_mem_negRadical`: `P(α) ∩ U(-α) = 1`. The radical of `-α` is
  the radical of the opposite cocharacter (`groupHom_neg_comp_eq_oppositeCocharacter`), and
  `Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic` gives the trivial intersection.
- `outerLevi_conj_mem_negRadical`: for `m ∈ M(α)` and `u ∈ U(-α)`, `m⁻¹ u m ∈ U(-α)`. The Levi
  subgroups of `α` and `-α` agree (`Dynamic.centralizer_groupHom_neg`), and the Levi subgroup
  of `-α` normalizes its radical (`decomposition`).
- `auxiliary_unipotent_inf_le_neg` (for connected reductive `G` and a maximal split torus):
  `U(-aux(α, β)) ∩ U(aux(-α, β)) ⊆ U(-α)`. By
  `RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots` it suffices that every relative root
  `c` with `⟨c, aux(-α, β)⟩ > 0` and `⟨c, aux(α, β)⟩ < 0` has `⟨c, α⟩ < 0`. The sign criteria
  `auxiliaryCocharacter_pairing_pos_iff` and `auxiliaryCocharacter_pairing_neg_iff` give
  `⟨c, -α⟩ > 0`, or `⟨c, α⟩ = 0` and `⟨c, β⟩ > 0`; and `⟨c, α⟩ < 0`, or `⟨c, α⟩ = 0` and
  `⟨c, β⟩ < 0`. The case `⟨c, α⟩ = 0` would need both signs of `⟨c, β⟩`.
- `auxiliary_exists_mul_outer` (over a nonarchimedean local field, `G` connected reductive,
  maximal split torus): every point `x` of `U(aux(-α, β))` is a product `x = n u` with
  `n ∈ P(aux(α, β))` and `u ∈ U(-α)`. This is the decomposition
  `Ũ_s ⊆ P_s Ū'` of the radical of `P̃_s`.

### Further root-group inclusions

- `Langlands.GroupScheme.groupHom_neg_comp_eq_oppositeCocharacter`: the inverse of `groupHom x ≫ i` is `groupHom (-x) ≫ i`.
- `mem_outerLevi_of_mem_parabolic_of_mem_negParabolic`: `P(α) ∩ P(-α) ⊆ M(α)`.
- `auxiliaryRadical_le_outer`: `U(ψ₊) ⊆ P(α)`.
- `auxiliaryLevi_le_outer`: `M(ψ₊) ⊆ M(α)`.
- `negRadical_le_auxiliaryRadical`: `U(-α) ⊆ U(ψ₋)`.
- `negRadical_le_auxiliaryInverseRadical` (reductive): `U(-α) ⊆ U(ψ₊⁻¹)`.
- `auxiliaryRadical_inf_le_outerLevi`: `U(ψ₊) ∩ U(ψ₋) ⊆ M(α)`.
- `auxiliaryInverseRadical_inf_le_outerLevi` (reductive): `U(ψ₊⁻¹) ∩ U(ψ₋⁻¹) ⊆ M(α)`.
- `auxiliary_unipotent_inf_le_outer` (reductive): `U(ψ₊) ∩ U(ψ₋⁻¹) ⊆ U(α)`.
- `auxiliaryRadical_conj_mem_negRadical`: `U(ψ₋)` normalizes `U(-α)`: for `x ∈ U(ψ₋)` and
  `n ∈ U(-α)`, `x n x⁻¹ ∈ U(-α)`.
- `eq_one_of_mem_auxiliaryRadical_of_mem_negRadical`: `U(ψ₊) ∩ U(-α) = 1`.

### Outer test subgroups

Here `F` carries a topology and the rational points carry `rationalPointTopology`.

- `IsOuterTestSubgroup i α β Q`, for an open subgroup `Q` of `G(F)`: the conjunction of
  1. `DynamicOppositeNonvanishing.HasOppositeIwahoriFactorization ψ₊ Q`: every `k ∈ Q` is a
     product `o z w` with `o ∈ Q ∩ U(ψ₊⁻¹)`, `z ∈ M(ψ₊)` and `w ∈ Q ∩ U(ψ₊)` (then
     `z = o⁻¹ k w⁻¹` lies in `Q ∩ M(ψ₊)`; the condition is pointwise and does not say that `Q`
     is a product of subsets with the whole of `M(ψ₊)` in the middle);
  2. `CommonLeviSplitting.IsCommonLeviSplitting Q ψ₊ ψ₋`: the four intersections
     `Q ∩ U(ψ₋)`, `Q ∩ U(ψ₋⁻¹)` split along `ψ₊`, and `Q ∩ U(ψ₊)`, `Q ∩ U(ψ₊⁻¹)` split
     along `ψ₋`. Here `Q ∩ U(m)` *splits along* `t` (`CommonLeviSplitting.SplitsAlong`) when
     every point of `Q ∩ U(m)` is a product `a b` with `a ∈ Q ∩ U(t⁻¹) ∩ U(m)` and
     `b ∈ Q ∩ U(m) ∩ U(t)`.

  The definition is internal to the Library, not taken from the source. It collects the
  factorization properties of a small open subgroup `Q` that are used to show that,
  for a section `f` supported in `P(ψ₊)Q`, the restriction of `J_{P(ψ₋)|P(ψ₊)} f` to `M(α)`
  is supported in `(P(ψ₊) ∩ M(α))(Q ∩ M(α))`; this module proves the factorizations, not
  that support statement.

Over a nonarchimedean local field, with `G` smooth over `F`:

- `exists_factored_isCommonLeviSplitting`: if two cocharacters `χ` and `ψ` have the same
  points of their Levi subgroups, every neighbourhood of `1` in `G(F)` contains a compact open
  subgroup `Q` with an Iwahori factorization along `χ`
  (`HasOppositeIwahoriFactorization χ Q`) and a common-Levi splitting for `χ` and `ψ`.
- `exists_isOuterTestSubgroup`: every neighbourhood of `1` contains a compact outer test
  subgroup.

Consequences, for an outer test subgroup `Q` (reductive):

- `IsOuterTestSubgroup.exists_mul_negRadical`: every `k ∈ Q` is a product `k₁ k₂` with
  `k₁ ∈ Q ∩ P(α)` and `k₂ ∈ Q ∩ U(-α)`.
- `IsOuterTestSubgroup.projection_mem`: for `k ∈ Q ∩ P(α)`, the `M(α)`-component of `k`
  (the projection of `decomposition (groupHom α ≫ i)`, `k = m u` with `m ∈ M(α)`,
  `u ∈ U(α)`) lies in `Q`.

For any open subgroup `V` (reductive):

- `auxiliary_targetRadical_decomposition`: if `V ∩ U(ψ₋)` splits along `ψ₊`, as it does for
  an outer test subgroup, then every point of `V ∩ U(ψ₋)` is a product `b n` with
  `b ∈ V ∩ U(ψ₊) ∩ U(ψ₋)` and `n ∈ V ∩ U(-α)`.

## Proof of the opposite outer cell

Put `t = aux(α, β)⁻¹` (`Dynamic.inverseCocharacter`) and `m = aux(-α, β)`. Their Levi subgroups
agree: both equal `M(α) ∩ M(β)` by `Dynamic.centralizer_inverseCocharacter`,
`auxiliaryCocharacter_spec` for `(α, β)` and `(-α, β)`, and `Dynamic.centralizer_groupHom_neg`.
For two cocharacters with a common Levi subgroup,
`Plancherel.StandardIntertwining.CommonLeviSplitting.exists_mul_of_mem` writes every point of
`U(m)` as `a b` with `a ∈ U(t⁻¹) ∩ U(m)` and `b ∈ U(m) ∩ U(t)`. Here `t⁻¹ = aux(α, β)`
(`Dynamic.inverseCocharacter_inverseCocharacter`), so `a ∈ U(aux(α, β)) ⊆ P(aux(α, β))`. The
radical of `t` is the radical of `-aux(α, β)` (`groupHom_neg_comp_eq_oppositeCocharacter`), so
`b ∈ U(-aux(α, β)) ∩ U(aux(-α, β)) ⊆ U(-α)` by `auxiliary_unipotent_inf_le_neg`.

## Proofs of the further inclusions

- The inverse of `groupHom x ≫ i` is the opposite cocharacter
  (`groupHom_neg_comp_eq_oppositeCocharacter`).
- `P(α) ∩ P(-α) ⊆ M(α)`: write `x ∈ P(α)` as `m u` with `m ∈ M(α)` (the projection of
  `decomposition`) and `u = m⁻¹ x ∈ U(α)`. As `M(α) = M(-α) ⊆ P(-α)`, `u` also lies in
  `P(-α)`, and `P(-α) ∩ U(α) = 1` by `eq_one_of_mem_outerParabolic_of_mem_negRadical` for `-α`.
  So `x = m`.
- `U(ψ₊) ⊆ P(ψ₊) ⊆ P(α)`, and `M(ψ₊) = M(α) ∩ M(β)` by `auxiliaryCocharacter_spec`.
- `U(-α) ⊆ U(ψ₋)` is the third clause of `auxiliaryCocharacter_spec` for `(-α, β)`.
- `U(ψ₊⁻¹)` is the radical of `-aux(α, β)`, which has the same dynamic subgroups as
  `aux(-α, -β)` (`auxiliaryCocharacter_neg_sameDynamicChamber`); so
  `U(-α) ⊆ U(aux(-α, -β)) = U(ψ₊⁻¹)`.
- `U(ψ₊) ∩ U(ψ₋) ⊆ P(α) ∩ P(-α) ⊆ M(α)`.
- `U(ψ₊⁻¹) = U(aux(-α, -β)) ⊆ P(-α)` and `U(ψ₋⁻¹) = U(aux(α, -β)) ⊆ P(α)`, again by
  `auxiliaryCocharacter_neg_sameDynamicChamber`; so their intersection lies in `M(α)`.
- `U(ψ₊) ∩ U(ψ₋⁻¹) ⊆ U(α)` is `auxiliary_unipotent_inf_le_neg` for `(-α, β)`, since
  `U(ψ₋⁻¹)` is the radical of `-aux(-α, β)`.
- `U(ψ₋) ⊆ P(-α)`, and `P(-α)` normalizes `U(-α)` (`decomposition`).
- `U(ψ₊) ∩ U(-α) ⊆ P(α) ∩ U(-α) = 1`.

## Proofs for outer test subgroups

**Existence.** The proof of `exists_factored_isCommonLeviSplitting` is that of
`CommonLeviSplitting.exists_isCommonLeviSplitting`: inside a compact open subgroup `V₀ ⊆ W`,
`CommonLeviSplitting.exists_iwahoriCut` gives a `ψ`-Iwahori subgroup `V`, and inside `V` a
`χ`-Iwahori subgroup `Q` whose radical parts along `χ` and `χ⁻¹` are cut out by
`V`-membership of conjugates by powers of a central contracting point `g`. The splittings
along `χ` come from the Iwahori factorization of `Q` (`splitsAlong_of_factor`), those along
`ψ` from the cut-out description (`splitsAlong_of_conj_mem`). The same `exists_iwahoriCut`
also provides the Iwahori factorization of `Q` along `χ`, which is recorded as well. For
`exists_isOuterTestSubgroup`, `ψ₊` and `ψ₋` have the same Levi subgroup `M(α) ∩ M(β)`
(`auxiliaryCocharacter_spec` and `Dynamic.centralizer_groupHom_neg`).

**Outer factorization.** Let `k ∈ Q`. Factor `k⁻¹ = o z w` along `ψ₊`. The splitting of
`Q ∩ U(ψ₊⁻¹)` along `ψ₋`, taken in the reverse order
(`StandardIntertwining.HasCompactOpenProduct.swap`), writes `o = b a` with
`b ∈ Q ∩ U(ψ₊⁻¹) ∩ U(ψ₋) ⊆ U(-α)` (`auxiliary_unipotent_inf_le_neg`) and
`a ∈ U(ψ₋⁻¹) ∩ U(ψ₊⁻¹) ⊆ M(α)`. Then `k = (a z w)⁻¹ b⁻¹`, and `k₁ = k b = (a z w)⁻¹` lies in
`Q` and in `P(α)`, because `a, z ∈ M(α)` and `w ∈ U(ψ₊) ⊆ P(α)`; `k₂ = b⁻¹ ∈ Q ∩ U(-α)`.

**Levi projection.** Let `k ∈ Q ∩ P(α)` and factor `k = o z w` along `ψ₊`; then
`z = o⁻¹ k w⁻¹ ∈ Q`. The splitting of `Q ∩ U(ψ₊⁻¹)` along `ψ₋` writes `o = a b` with
`a ∈ Q ∩ U(ψ₋⁻¹) ∩ U(ψ₊⁻¹) ⊆ M(α)` and `b ∈ U(ψ₊⁻¹) ∩ U(ψ₋) ⊆ U(-α)`. Since
`b = a⁻¹ k w⁻¹ z⁻¹ ∈ P(α)` and `P(α) ∩ U(-α) = 1`, `b = 1`. The splitting of `Q ∩ U(ψ₊)`
along `ψ₋`, in the reverse order, writes `w = m u` with `m ∈ Q ∩ U(ψ₊) ∩ U(ψ₋) ⊆ M(α)` and
`u ∈ U(ψ₋⁻¹) ∩ U(ψ₊) ⊆ U(α)`. So `k = (a z m) u` with `a z m ∈ Q ∩ M(α)` and `u ∈ U(α)`, and
`IsSemidirectDecomposition.projection_eq_iff` identifies `a z m` as the `M(α)`-component.

**Target radical.** The splitting of `V ∩ U(ψ₋)` along `ψ₊`, in the reverse order, writes
`x = b n` with `b ∈ V ∩ U(ψ₋) ∩ U(ψ₊)` and `n ∈ V ∩ U(ψ₊⁻¹) ∩ U(ψ₋) ⊆ U(-α)`.
