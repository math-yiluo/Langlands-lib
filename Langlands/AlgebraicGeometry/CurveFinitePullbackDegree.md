# Degrees of pullbacks of invertible modules along finite morphisms of curves

Module `Langlands.AlgebraicGeometry.CurveFinitePullbackDegree`, namespace
`Langlands.AlgebraicGeometry`. The module imports `Langlands.MathlibBase` and modules of
weil-conjectures, whose sheaves of modules, Euler characteristics and
degrees it uses. It proves, over an arbitrary field `k`, that pulling an invertible module back
along a finite morphism of curves multiplies its degree by the degree of the extension of
function fields (Stacks Project, Lemma 33.44.11, Tag 0AYZ), together with the facts about
twists, flatness and ranks that the proof needs.

## Conventions

- `X.Modules` is the category of `𝒪_X`-modules of weil-conjectures, with its tensor product
  `⊗`, the pullback functor `Scheme.Modules.pullback g` (`g^*`) and the pushforward functor
  `Scheme.Modules.pushforward g` (`g_*`). The tensor unit `𝟙_ X.Modules` is `𝒪_X`.
- `M.eulerChar k` is `χ(M) = Σ_q (-1)^q dim_k H^q(X, M)` and `M.degree k` is
  `deg M = χ(M) - χ(𝒪_X)` (`AlgebraicGeometry.Scheme.Modules.degree`, Stacks 0AYQ for an
  invertible `M`).
- A "smooth proper curve with `H⁰(X, 𝒪_X) = k`" is a `k`-scheme `X` (`[X.Over (Spec (.of k))]`)
  with `[SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]`, `[IsProper (X ↘ Spec (.of k))]` and
  `[Scheme.GlobalSectionsBijective k X]`. weil-conjectures derives the last instance from
  geometric connectedness and geometric reducedness
  (`AlgebraicGeometry.Scheme.GlobalSectionsBijective.of_geometricallyConnected`), and smooth
  morphisms are geometrically reduced.

## Results

| Declaration | Statement |
|---|---|
| `Scheme.Modules.eulerChar_tensorObj_eq_eulerChar_add_rank_mul_degree k r E ℒ` | `X` a smooth proper curve with `H⁰(X, 𝒪_X) = k`, `E` finite locally free of rank `r` (`E.IsFiniteLocallyFreeOfRank r`), `ℒ` invertible: `χ(E ⊗ ℒ) = χ(E) + r · deg ℒ` |
| `Scheme.Modules.degree_pullback_eq_rank_mul_degree k g n ℒ` | `X` as above, `g : Y ⟶ X` a morphism of `k`-schemes over `k` (`g.IsOver`) with `IsAffineHom g`, `g_* 𝒪_Y` finite locally free of rank `n`, `ℒ` invertible on `X`: `deg (g^*ℒ) = n · deg ℒ`, the degree on the left taken on `Y` |
| `Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint f hgen` | `X` integral and smooth of relative dimension one over `k`, `Y` integral, `f : Y ⟶ X` with `hgen : f (genericPoint Y) = genericPoint X`: `Flat f` |
| `Scheme.Hom.locallyOfFinitePresentation_of_isFinite f` | `X` smooth of relative dimension one over `k`, `f : Y ⟶ X` finite: `LocallyOfFinitePresentation f` |
| `Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint f hgen x` | `X`, `Y`, `hgen` as in the flatness result and `f` finite: for every point `x` of `X`, `f.finrank x = [k(Y) : k(X)]` |
| `Scheme.Hom.isFiniteLocallyFreeOfDegree_finrank_functionField f hgen` | same data: `f.IsFiniteLocallyFreeOfDegree [k(Y) : k(X)]` |
| `Scheme.Modules.isFiniteLocallyFreeOfRank_pushforward_unit_finrank_functionField f hgen` | same data: `f_* 𝒪_Y` is finite locally free of rank `[k(Y) : k(X)]` |
| `Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree k f hgen ℒ` | `X` a smooth proper integral curve with `H⁰(X, 𝒪_X) = k`, `Y` an integral `k`-scheme, `f : Y ⟶ X` finite and over `k` with `hgen`, `ℒ` invertible on `X`: `deg (f^*ℒ) = [k(Y) : k(X)] · deg ℒ` |

In the last four rows `[k(Y) : k(X)]` is `Module.finrank X.functionField Y.functionField` for
the algebra structure `(f.functionFieldMap hgen).hom.toAlgebra`, the map of function fields
induced by `f` (`AlgebraicGeometry.Scheme.Hom.functionFieldMap`), which is the algebra structure
of the statements of `Langlands.Correspondence.Laumon.CurveRiemannHurwitz`. In
`Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint`, `f.finrank x` is Mathlib's
rank of the finite flat morphism `f` at `x` (`AlgebraicGeometry.Scheme.Hom.finrank`), the rank of
`f_* 𝒪_Y` at `x`.

The two pullback degree results compute `χ(Y, f^*ℒ)` and `χ(Y, 𝒪_Y)` on `X` by pushforward.

## Proofs

**Twist.** `eulerChar_tensorObj_eq_eulerChar_add_rank_mul_degree` is Stacks Lemma 33.44.7
(Tag 0AYX) for `V = ℒ` of rank one, where Stacks' degree of `E` is `χ(E) - r χ(𝒪_X)`. The proof is
by induction on `r`, along the lines of weil-conjectures' proof of the vector-bundle Riemann–Roch
theorem `AlgebraicGeometry.Scheme.Modules.eulerChar_eq_degree_exteriorPower_add`.

- For `r = 0`, `E` is zero (`isZero_of_isFiniteLocallyFreeOfRank_zero`), hence so is `E ⊗ ℒ`,
  because tensoring with an invertible module is an equivalence
  (`isEquivalence_tensorRight`). Both Euler characteristics vanish.
- For positive rank `r + 1`, some invertible `ℳ` has a nonzero morphism `φ : ℳ ⟶ E`
  (`exists_hom_ne_zero`, Serre's theorem A for an ample line bundle). `φ` is nonzero at the
  generic point because `E` is torsion-free (`eq_zero_of_stalkLinearMap_genericPoint_eq_zero`),
  and `exists_shortExact_of_stalkLinearMap_ne_zero` (the saturation of the image of `φ`) gives a
  short exact sequence `0 → L → E → Q → 0` with `L` invertible and `Q` finite locally free of rank
  `r`. Tensoring with `ℒ` is exact (an equivalence of abelian categories), so
  `0 → L ⊗ ℒ → E ⊗ ℒ → Q ⊗ ℒ → 0` is short exact, with coherent terms
  (`isQuasicoherent_tensorObj`, `isFinitePresentation_tensorObj`). Additivity of `χ` on both
  sequences (`eulerChar_eq_add_of_shortExact_of_isCoherent`), additivity of the degree of
  invertible modules, `deg (L ⊗ ℒ) = deg L + deg ℒ` (`degree_tensorObj`), and the induction
  hypothesis for `Q` give `χ(E ⊗ ℒ) = χ(L) + deg ℒ + χ(Q) + r deg ℒ = χ(E) + (r + 1) deg ℒ`.

**Pullback degree for a locally free pushforward.** `degree_pullback_eq_rank_mul_degree` is the
computation of the proof of Stacks Lemma 33.44.11 (Tag 0AYZ).

- `χ(Y, g^*ℒ) = χ(X, g_* g^*ℒ)` and `χ(Y, 𝒪_Y) = χ(X, g_* 𝒪_Y)`, since `g` is affine and both
  modules are quasi-coherent (`eulerChar_pushforward_of_isAffineHom`). The pullback `g^*ℒ` is
  invertible by `IsInvertible.pullback`.
- `g_* g^*ℒ ≅ g_* 𝒪_Y ⊗ ℒ` by the projection formula (`nonempty_pushforward_pullback_iso`).
- `χ(g_* 𝒪_Y ⊗ ℒ) = χ(g_* 𝒪_Y) + n deg ℒ` (the twist result).

Hence `deg g^*ℒ = χ(Y, g^*ℒ) - χ(Y, 𝒪_Y) = n deg ℒ`.

**Flatness.** In `flat_of_apply_genericPoint_eq_genericPoint` flatness is checked on stalks
(`Flat.of_stalkMap`). The local ring `𝒪_{X,f(y)}` is a valuation ring
(`AlgebraicGeometry.Scheme.valuationRing_stalk`, a discrete valuation ring at a closed point, a
field at the generic point), hence a Bézout domain, over which a module is flat if and only if it
is torsion-free (`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`). Composing the stalk map
`𝒪_{X,f(y)} → 𝒪_{Y,y}` with `𝒪_{Y,y} → 𝒪_{Y,η_Y}` gives
`𝒪_{X,f(y)} → 𝒪_{X,f(η_Y)} → 𝒪_{Y,η_Y}` (`Scheme.Hom.stalkSpecializes_stalkMap`), where the first
map is injective on the integral `X` (`AlgebraicGeometry.Scheme.injective_stalkSpecializes`) and the
second is a ring map out of the field `𝒪_{X,f(η_Y)} = 𝒪_{X,η_X} = k(X)` (by `hgen`). The stalk map
is thus injective, and `𝒪_{Y,y}` is a torsion-free module over `𝒪_{X,f(y)}` because it is a domain.

**Finite presentation.** `X` is locally of finite type over `k`, hence locally noetherian, and a
finite morphism to a locally noetherian scheme is locally of finite presentation
(`LocallyOfFinitePresentation.iff_locallyOfFiniteType`).

**Rank.** For `f` finite, flat and locally of finite presentation, `x ↦ f.finrank x` is locally
constant (`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_finrank`), hence constant on the
irreducible `X`. At the generic point it is `[k(Y) : k(X)]`
(`AlgebraicGeometry.Scheme.Hom.finrank_genericPoint_eq_finrank_functionField`, whose algebra
structure `f.functionFieldMap f.apply_genericPoint_of_flat` is the one given by `hgen`, by proof
irrelevance). The rank is the fibre degree (`AlgebraicGeometry.Scheme.Hom.finrank_eq_fiberDegree`),
so `f` is finite locally free of degree `[k(Y) : k(X)]`, and
`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_pushforward_unit` gives the rank of
`f_* 𝒪_Y`.

**Pullback degree for curves.** `degree_pullback_eq_finrank_functionField_mul_degree` combines
the last result with `degree_pullback_eq_rank_mul_degree`.

## Sources

- The Stacks Project, Section 33.44 "Degrees on curves" (Tag 0AYQ), Definition 33.44.1 (the
  degree `χ(ℰ) - n χ(𝒪_X)`), Lemma 33.44.7 (Tag 0AYX, `deg (ℰ ⊗ 𝒱) = rk ℰ deg 𝒱 + rk 𝒱 deg ℰ`)
  and Lemma 33.44.11 (Tag 0AYZ, the pullback degree for a nonconstant morphism of proper
  curves, with the proof followed here). The retained copy has literature ID
  `stacks-0AYQ-degrees-on-curves-2026-11-26` (HTML snapshot of 26 November 2026, SHA-256
  `af06f10bef7e06ebf733e066148a84c2bbb3573cbbc40652ee22b05bdb8fd135`).

## Axioms

`#print axioms` for `Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree` reports
only `propext`, `Classical.choice` and `Quot.sound`.
