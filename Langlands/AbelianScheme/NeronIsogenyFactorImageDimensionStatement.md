# The dimension of the special image of an isogeny-factor endomorphism

`Langlands.AbelianScheme.NeronIsogenyFactorImageDimensionStatement` says the
following. Let `A` be an isogeny factor of an abelian variety `J` over the
fraction field of a discrete valuation ring, through `f : J ⟶ A` and
`i : A ⟶ J` with `f ∘ i = n`, and let `ε` be the endomorphism of the Néron
model of `J` extending `i ∘ f`. If the geometric special identity component
`G` of that Néron model is semiabelian, then the image of `G` under `ε` has
dimension at least `dim A`. The module states the proposition and does not
prove it.

## Statement

For every universe `u`, take the following data.

- A discrete valuation ring `W` with fraction field `L` (`IsFractionRing W L`).
- Abelian schemes `A` and `J` over `Spec L`, homomorphisms `f : J ⟶ A` and
  `i : A ⟶ J`, and a natural number `n` with `0 < n` and `i ≫ f = n • 𝟙 A`.
  The composition is in diagrammatic order: `f ∘ i` is multiplication by `n`
  on `A`.
- A natural number `d` with `SmoothOfRelativeDimension d A.X.hom`, that is,
  `d = dim A`.
- A Néron model `N : NeronModel W L J` (from
  `Langlands/AbelianScheme/NeronModel.lean`) and an endomorphism
  `ε : N.group ⟶ N.group` whose generic fibre is `f ≫ i`:
  `AbelianScheme.commHom (f ≫ i) ≫ N.genericIso.hom = N.genericIso.hom ≫
  (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map ε`.
  By the Néron mapping property such an `ε` exists and is unique
  (`NeronModel.exists_hom_extension`).
- An algebraically closed field `Ω` and a ring homomorphism
  `τ : ResidueField W →+* Ω`; they define the geometric point
  `γ = Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap W (ResidueField W)`
  of `Spec W` over the closed point.
- A commutative group scheme `G` over `Spec Ω` with a homomorphism
  `j : G ⟶ (CommGroupScheme.baseChange γ).obj N.group` representing the
  relative identity component (`IsRelativeIdentityComponent _
  (CommGroupScheme.groupHom j)`, from
  `Langlands/GroupScheme/RelativeIdentityComponent.lean`), such that
  `Nonempty (SplitSemiabelianPresentation G)` (from
  `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`): `G`
  is an extension of an abelian variety by a split torus.
- An endomorphism `ε₀ : G ⟶ G` with
  `ε₀ ≫ j = j ≫ (CommGroupScheme.baseChange γ).map ε`, the restriction of the
  special fibre of `ε` to `G`.

The conclusion: `(d : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range
(CommGroupScheme.groupHom ε₀).hom.hom.left.base)`. The set is the image of
the underlying continuous map of `ε₀` in the underlying topological space of
`G`, with the subspace topology, and `topologicalKrullDim` is Mathlib's
Krull dimension of a topological space (the supremum of lengths of chains of
irreducible closed subsets). For the image of a homomorphism of algebraic
groups over a field, which is closed, this is its dimension.

## Why it holds

The module contains no proof; the following argument (step 2 of the
argument on the page of `StrictHenselianIsogenyFactorFiniteKernelStatement`)
shows why the statement holds. Let `g = dim J`; the group `G` has dimension
`g`, the relative dimension of the smooth model `N`.

1. Put `E = f ≫ i` (that is, `i ∘ f`) and `E' = n - E` in `End(J)`. Then
   `E + E' = n` and `f ∘ E' = n f - f i f = 0`, so `E'` maps `J` into
   `ker f`. Both extend to `N`, `E` by `ε` and `E'` by `n - ε`, and act on `G`
   by `ε₀` and `n - ε₀`.
2. Multiplication by `n` is surjective on the semiabelian group `G`, so
   `G = ε₀(G) + (n - ε₀)(G)` and `dim ε₀(G) + dim (n - ε₀)(G) ≥ g`.
3. As `f ∘ i = n`, `f` is surjective and `ker f` has dimension `g - d`. Its
   schematic closure `Z` in `N` is flat over `W`, so its special fibre has
   dimension at most `g - d`. The identity component of `N` is flat over `W`,
   so its generic fibre is schematically dense in it; `E'` maps that generic
   fibre into `ker f`, hence maps the identity component of `N` into `Z`.
   Thus `(n - ε₀)(G)` lies in the special fibre of `Z` over `Ω`, and
   `dim (n - ε₀)(G) ≤ g - d`.
4. Hence `dim ε₀(G) ≥ g - (g - d) = d`.

## Sources

The statement is a derived one: it is step 2 of the argument on the page of
`StrictHenselianIsogenyFactorFiniteKernelStatement`
(`Langlands/AbelianScheme/StrictHenselianIsogenyFactorFiniteKernelStatement.md`),
which follows the methods of Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §7.3 and §7.4. The surjectivity of multiplication by `n` on a
semiabelian group over an algebraically closed field is used in the proof of
§7.3, Lemma 2 (printed p. 179; PDF p. 186): multiplication by a positive
integer is surjective on abelian varieties and on tori.
