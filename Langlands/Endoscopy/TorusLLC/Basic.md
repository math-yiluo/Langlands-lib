# Normalized correspondences for tori: the data and the conditions

This module fixes the vocabulary in which the Library states the local Langlands
correspondence for tori (`Langlands.Endoscopy.TorusLLC.Statement`). All declarations are
in the namespace `Langlands.Endoscopy.TorusLLC`. Throughout, `F` is a field, `F̄` is
Mathlib's `AlgebraicClosure F`, and `q : W →ₜ* Gal(F̄/F)` is a continuous homomorphism
from a topological group, such as the projection of a local Weil group.

## Weil subgroups and reciprocity data

- `weilSubgroup q E`, for an intermediate field `E` of `F̄/F`, is the preimage under `q`
  of `E.fixingSubgroup`, the automorphisms fixing `E` pointwise. For the local Weil group
  and a finite `E` this is the Weil group `W_E ⊂ W_F`.
- `Reciprocity q` is the type of families `r` of group homomorphisms
  `r_E : weilSubgroup q E →* Eˣ`, one for every finite-dimensional `E`. Nothing is
  assumed about them here; the conventions are in `Langlands.Endoscopy.TorusLLC.Reciprocity`.
- `Reciprocity.inv r` is the pointwise inverse `w ↦ r_E(w)⁻¹`, the opposite convention.

## The induced torus `Res_{E/F} 𝔾ₘ`

For a finite-dimensional intermediate field `E`:

- `inducedTorus E` is `WeilGm.commGroupScheme (CommRingCat.of F) E`, the Weil
  restriction of the multiplicative group (Milne, *Algebraic Groups*, 2.55), whose points
  in an `F`-algebra `R` are `(E ⊗_F R)ˣ`.
- `inducedTorus_isTorus` (characteristic zero, where `E/F` is separable) is
  `WeilGm.isTorus_of_finite_separable`.
- `inducedPointsEquiv E : TorusPoints F (inducedTorus E) ≃* Eˣ` is the point comparison
  `Corepresented.affinePointsEquiv` of the corepresented group scheme at the test algebra
  `F`, followed by the unit map of the right unit isomorphism `E ⊗_F F ≃ E`.
- `identityCocharacter E` is the geometric cocharacter of `Res_{E/F} 𝔾ₘ` that
  `WeilGm.separableEmbeddingCocharacterEquiv` sends to the indicator function of the
  identity embedding `E.val : E → F̄`. Under the embedding coordinates
  `(E ⊗_F F̄)ˣ ≅ ∏_{τ : E → F̄} F̄ˣ` it is `s ↦ (s` at `E.val`, `1` elsewhere`)`. The
  Galois action on cocharacters is `(σ m)(τ) = m(σ⁻¹ ∘ τ)`, so the automorphisms fixing
  `E` fix this cocharacter.

## Points

`pointsHom f : TorusPoints F T →ₜ* TorusPoints F U` is postcomposition with a morphism
`f : T ⟶ U` of commutative group schemes on the actual `F`-points
(`GroupScheme.affinePointsTarget`), continuous for the regular-function topology by
`continuous_affinePointsTarget`.

## Correspondences

Assume a topology on `F`. A `Correspondence q` assigns to every torus `T` over `F` a
homomorphism

$$L_T : Z^1_{\mathrm{cts}}(W,\widehat T) \longrightarrow \operatorname{Hom}_{\mathrm{cts}}(T(F),\mathbb C^\times),$$

where the cocycles are `Cover.ordinaryCocycles (torusAction F F̄ T) q`, the continuous
one-cocycles of `W` acting through `q` on the analytic dual torus
`T̂ = Hom(X_*(T_{F̄}), ℂˣ)` (`Cover.AnalyticDual`, written in cocharacter coordinates),
and the characters are continuous homomorphisms on `Cover.TorusPoints F T`, the actual
rational points with their regular-function topology. `Correspondence.inv L` is the
pointwise inverse of the characters.

- `IsNaturalCorrespondence q L` states two things. First, every `L_T` satisfies
  `Cover.IsOrdinaryTorusLLC`: it is surjective; `L_T z = L_T z'` exactly when
  `z' = a · z · (q(·) • a⁻¹)` for some `a ∈ T̂`; and `z` has image in a compact subset
  of `T̂` exactly when every value of `L_T z` has absolute value one. Second, for every
  morphism of tori `f : T ⟶ U`, `Cover.IsNaturalTorusLLC` holds for the cocharacter map
  `Cover.torusLatticeHom F F̄ f` and `pointsHom f`: if `z'` is the pullback of a cocycle
  `z` for `U` along `f_* : X_*(T) → X_*(U)`, then `L_T z' = L_U z ∘ f`.
- `IsInducedNormalized q r L` (characteristic zero) states that for every finite `E`,
  every cocycle `z` for `Res_{E/F} 𝔾ₘ` and every `w ∈ W_E`,

  $$L_{\mathrm{Res}_{E/F}\mathbb G_m}(z)\bigl(r_E(w)\bigr) = z(w)\bigl(\nu_E\bigr),$$

  where `r_E(w) ∈ Eˣ` is read as a point by `inducedPointsEquiv` and `ν_E` is
  `identityCocharacter E`. The right side is the restriction of `z` to `W_E` evaluated at
  the coordinate of the identity embedding, a homomorphism `W_E → ℂˣ`. This is the
  normalization by Shapiro's lemma and local class field theory, with the reciprocity
  data `r` in place of local class field theory.
- `IsNormalizedTorusLLC q r L` is the conjunction of the two.

## Sources

The correspondence for tori is Langlands' theorem, as stated in A. Borel, *Automorphic
L-functions*, Corvallis Part II (1979), §9.1–9.2, printed pp. 41–42 (PDF pp. 50–51),
source `borel-1979-automorphic-l-functions`: `H¹(W_k, T̂) ≅ Hom_cts(T(k), ℂˣ)`
canonically, from Langlands' *Representations of abelian algebraic groups*, Theorem 1.
The unitarity and boundedness clause of `Cover.IsOrdinaryTorusLLC` is T. Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Appendix B, Lemma B.1,
pp. 73–74 (source `kaletha-covers-2209-14357-v2`); the same appendix records the
functoriality in the torus. The conditions are stated on representatives rather than on
classes, as in `Cover.IsOrdinaryTorusLLC`; together with surjectivity and the fibre
condition this is the same as the isomorphism on `H¹`. The induced-torus normalization is
the standard one through Shapiro's lemma; the identification of `Res_{E/F} 𝔾ₘ` with
its embedding coordinates and Galois action is the Library's
`WeilGm.separableEmbeddingCocharacterEquiv_galoisRepresentation`.

This module contains definitions only: it does not assert that a correspondence exists.
