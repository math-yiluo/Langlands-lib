# Étale origin of the finite-coefficient Artin–Schreier sheaf

The module `Langlands.AlgebraicGeometry.FiniteArtinSchreierComparison` compares two
constructions of the Artin–Schreier sheaf with finite coefficients on the pro-étale site.
One is the condensed construction of weil-conjectures, `condensedArtinSchreierSheaf`, which is
the image of a character projector on condensed module objects. The other is the pro-étale
pullback of the étale construction `Etale.artinSchreierSheaf`, the image of the corresponding
idempotent on étale sheaves of modules.

## Notation

- `T` is a finite discrete commutative topological ring, `Λ = Profinite.continuousMapRingObj T`
  the condensed ring of continuous `T`-valued functions, and `A = ModuleCat (ULift T)`.
- `Φf X` is the functor of the equivalence `finiteCoefficientModEquivalence X T` from module
  objects over `condensedRingObj Λ X` on the pro-étale site of `X` to pro-étale sheaves of
  `ULift T`-modules. `ν X = comparisonUpperStar A X` is the pullback of étale sheaves to the
  pro-étale site.
- `k` is a finite field, `X₁ = 𝔸¹_k` and `π : X₁ ⟶ X₁` the Artin–Schreier map `x ↦ x^q − x`,
  `q = #k`. Translation by `c ∈ k` is a deck transformation of `π`.
- For an additive character `ψ : k → T`, `ψc ψ` is `ψ` followed by the constant functions
  `T → Γ Λ` (`Profinite.continuousMapConstRingHom T`), and `ψe ψ` is `ψ` followed by
  `T ≃ ULift T`.

## Results

| Declaration | Statement |
| --- | --- |
| `nonempty_iso_finiteCoefficient_artinSchreier` | if `#k` is invertible in `ULift T`, then `(Φf X₁).obj (condensedArtinSchreierSheaf Λ k (ψc ψ)) ≅ (ν X₁).obj (Etale.artinSchreierSheaf (ψe ψ))` (as `Nonempty`) |
| `nonempty_iso_finiteCoefficient_artinSchreierSheafOf` | for a `k`-scheme `W` and a global function `b` on `W`, the same comparison for the sheaves of `b`: `(Φf W).obj (condensedArtinSchreierSheafOf Λ k W (ψc ψ) b) ≅ (ν W).obj (Etale.artinSchreierSheafOf W (ψe ψ) b)` |

Both theorems are in the namespace `Langlands.ProEtale` and report only `propext`,
`Classical.choice` and `Quot.sound` under `#print axioms`. All other declarations of the module
are private.

## Proof

**Direct images of the unit.** For a morphism `f : Y ⟶ X` there are two maps to the pro-étale
direct image `f_*` of the coefficient unit. `condensedPushUnitHom` comes from the direct-image
isomorphism of the finite-coefficient equivalence (`lowerStarFiniteCoefficientModEquivalenceIso`)
and the unit isomorphism of the monoidal functor `Φf Y`. `comparisonPushUnitHom` comes from the
étale to pro-étale direct-image comparison (`lowerStarComparisonUpperStarBaseChange`) and the
unit isomorphism of `ν Y`. Both are isomorphisms, the second for quasi-compact
quasi-separated `f` (`isIso_lowerStarComparisonUpperStarBaseChange`). Together they give
`finiteCoefficientPushComparison : (Φf X).obj (f_* 𝟙) ≅ (ν X).obj (f_* 𝟙)`. The monoidal
structure on `Φf X` is the canonical tensor-normalized one of weil-conjectures
(`canonicalFiniteCoefficientTensor`). Its pullback comparison is monoidal
(`canonicalFiniteCoefficientPullTensor`).

**Deck maps.** For `g : Y ⟶ Y` with `g ≫ f = f`, the action of `g` on `f_* 𝟙` is the
direct image of the unit map `𝟙 ⟶ g_* 𝟙`, followed by `f_* g_* ≅ (g ≫ f)_* = f_*`. On the étale
side this is `Etale.lowerStarConstantSheafEndOfOver`. The general lemma
`map_unit_comp_pushforwardComparison` shows that a direct-image comparison carries the unit map
on one side to the unit map on the other. It needs a monoidal pullback comparison and the
compatibility of the adjunction units, which is the pinned
`unit_app_comp_map_conjugateIsoEquiv_symm_inv_app`. With the compatibility of the
direct-image comparisons with composition, this shows that both comparison maps intertwine
the condensed and the étale deck maps with the pro-étale one.
`finiteCoefficientPushComparison_deck` follows because `comparisonPushUnitHom` is a
monomorphism (`intertwine_of_comp_mono`).

**Translations.** For `f = π` and `g` the translation by `c`, the condensed deck map is the
translation action `condensedArtinSchreierTranslationAction` (`translationOnPushUnit_eq`). The
étale deck map is, by definition, `Etale.artinSchreierTranslationAction`. The pushforward
`condensedArtinSchreierPushforward Λ k` is definitionally `π_* 𝟙`, but it is a different
expression. The isomorphism `artinSchreierPushComparison` therefore precomposes
`finiteCoefficientPushComparison` with the image under `Φf X₁` of an `eqToIso`
(`isoOfEqObj`). The translation relation is transported to it by the general lemma
`isoOfEqObj_conj`, so every identification of definitionally equal objects is made before
`Φf X₁` is applied.

**Projectors.** The condensed projector is `∑_{a ∈ k} q⁻¹ ψ(−a) · σ_a`
(`condensedArtinSchreierProjector_eq_sum`), and the étale idempotent is the same sum with the
weights in `ULift T`. Under the constant-function map `ULift T → Γ Λ` the weights correspond.
`Φf X₁` sends multiplication by a constant scalar to multiplication by that scalar
(`map_continuousMapConstRingHom_smul`, from `finiteCoefficientModEquivalence_smul`), and `ν X₁`
is linear. Summing the translation relations (`intertwine_weighted_sums`) shows that
`artinSchreierPushComparison` intertwines the two projectors.

**Images and functions.** Both `Φf X₁` and `ν X₁` preserve finite limits and colimits, hence
images (`PreservesImage.iso`). An isomorphism intertwining two endomorphisms then induces an
isomorphism of their images (`iso_preserved_images`), which is
`nonempty_iso_finiteCoefficient_artinSchreier`. For a function `b`, both sheaves are pullbacks
along the map `W ⟶ 𝔸¹_k` defined by `b`. The finite-coefficient equivalence and the étale
comparison commute with pullback (`upperStarFiniteCoefficientModEquivalenceIso`,
`comparisonUpperStarCompUpperStarIso`). The definitional identifications of the two pulled-back
sheaves are made by `eqToIso` before the functors are applied (`isoOfEqObjs`).

## Source

The Artin–Schreier sheaf of a nontrivial additive character is defined in Katz–Laumon,
*Transformation de Fourier et majoration de sommes exponentielles*, Publ. Math. IHÉS 62 (1985),
(2.0), printed p. 369, following SGA 4½ [Sommes trig.] (1.7). The decomposition of the direct
image along a finite étale Galois cover with group `𝔽_q` into the summands of the additive
characters is Lemme (2.4.2), printed p. 374. The projector above is the averaging operator
onto one such summand. The direct-image, monoidal and pullback comparisons used in the proof
are those of weil-conjectures for finite coefficients and for the morphism from the pro-étale
to the étale site.
