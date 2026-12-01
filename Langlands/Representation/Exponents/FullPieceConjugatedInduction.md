# A full geometric-lemma piece as a conjugated parabolic induction

Module `Langlands.Representation.Exponents.FullPieceConjugatedInduction`. This is derived
internal content about the pieces of the ordinary geometric lemma.

The geometric lemma filters the ordinary Jacquet module of an induced representation. In
Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026),
Theorem VI.5.1 (printed pp. 161–162), the functor `r^G_Q i^G_P` has a filtration whose graded
pieces are `Φ_Z = i^L_{Q'} ∘ ι ∘ r^M_{P'}`. Here `z` is a double-coset representative,
`P' = M ∩ zQz⁻¹`, `Q' = L ∩ z⁻¹Pz`, and `ι` is conjugation by `z`. Waldspurger computes the
same filtration (*La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), I.3, printed p. 244) in another notation.
He takes the Jacquet module along a parabolic written `P' = M'U'` (the `Q = LU` here), and the
graded pieces are `I^{M'}_{M'∩w·P}(w π_{M∩w⁻¹·P'})`, with the Weyl representative inverted
relative to Renard's. The paragraph on V.1.1 below uses Waldspurger's notation. The Library's represented geometric lemma (`GeometricLemmaIntersectionDatum`, Renard VI.5.1)
describes the piece at `z` as `i^L_{Q'} e^* r^M_{P'} σ`, where `e : L'(F) ≃ M'(F)` is
conjugation by `z`. Call the piece *full* when `P' = M`. Then the inner Jacquet radical is
trivial, `r^M_{P'} σ` is `σ` itself, and the piece is an induction of a conjugate of `σ`.

This module identifies a full piece with a normalized induction from a subgroup of `L(F)`
conjugate to `Q'(F)`. It works for arbitrary actual parabolic triples `P = MN` and `Q = LU`
of a connected reductive group over a nonarchimedean local field `k` with `T2Space k`.

These pieces are used in the proof of Waldspurger's Proposition V.1.1 (printed p. 289), which
applies Lemmas III.3.3 and III.3.2. Lemma III.3.3 (printed p. 268) and its counterpart, Renard
VII.2.5 (printed p. 230), concern a tempered inducing representation `π`. They filter the
unitary part `(I_P^G π)^w_{P'}` of the Jacquet module, and the inner factor of each graded
piece, `I^{M'}_{M'∩s·P}(s π^w_{M∩s⁻¹·P'})`, is the unitary part of the inner Jacquet module.
For square-integrable `π`, Lemma III.3.2 (printed pp. 267–268) makes that unitary part vanish
unless `M ∩ s⁻¹·P' = M`, that is, unless `s·M ⊂ M'`. For these surviving indices the inner
Jacquet radical is trivial, and `π^w_M = π` because a square-integrable `π` has a unitary
central character. So the piece is the ordinary full piece `I^{M'}_{M'∩s·P}(sπ)`. The module
`RationalWeakExpansionFullPiece` identifies it, at the regular point of V.1.1, with the
Library's `lowerInducedRepresentation`.

## Generic representation lemmas (namespace `Representation`)

- `Equiv.restrictAlongMonoidHom`: an equivalence of representations `ρ ≃ σ` of `G` restricts to an
  equivalence `ρ ∘ f ≃ σ ∘ f` along a monoid homomorphism `f : K →* G`.
- `actionLinearEquiv ρ g₀`: the linear automorphism `ρ(g₀)`, with inverse `ρ(g₀⁻¹)`.
- `equivCompOfConj`: if `b x = g₀ (a x) g₀⁻¹` for all `x`, then `ρ(g₀)` is an equivalence
  `ρ ∘ a ≃ ρ ∘ b`.

## Point-level lemmas (namespace `Langlands.Aubert.General.RepresentedParabolic`)

- `rationalPoints_map_comp_apply'`: the point map of a composite is the composite of the
  point maps.
- `rationalPoints_map_leviInclusion_injective`: the point map of `L ⟶ Q ⟶ G` is injective.
  This follows from `leviPointsEquiv`.
- `mem_pointImage_iff_of_range_eq_inf`: if a subgroup `X ⟶ L` is cut out as
  `L ∩ z⁻¹ Y z` on every test scheme, then a point `w` of `L(F)` lies in `X(F)` exactly when
  `z w z⁻¹ ∈ Y(F)`. The proof uses `pointImage_eq_range_carrier` and
  `mem_pointImage_comp_innerIso`.
- `levi_pointImage_le`: `M(F) ⊆ P(F)` for the point images.
- `conj_mem_iff_of_mem_normalizer`: for `a` in the normalizer of `H`, `a b a⁻¹ ∈ H ↔ b ∈ H`.

## Results on a geometric-lemma datum

Fix `D : GeometricLemmaIntersectionDatum p l r … q lQ rQ … z`.

- `conjugatedLeviHom g hMM`. Let `M''` be a subgroup of `L(F)` with `x ∈ M''` exactly when
  `g⁻¹ x g ∈ L'(F)`. This is the homomorphism `M'' → M(F)` given by
  `x ↦ e(g⁻¹ x g)`, followed by the inclusion `M'(F) ⊆ M(F)`.
  `conjugatedLeviHom_apply` unfolds it.
- `nonempty_pieceFunctor_equiv_of_isIso`. Assume `D.p'` is an isomorphism (`P' = M`).
  Let `P'' = M''U''` be a semidirect decomposition in `L(F)`, with `U''` closed. Assume
  `P''`, `M''` and `U''` are the conjugates by `g ∈ L(F)` of `Q'(F)`, `L'(F)` and `U'(F)`:
  for example `x ∈ P'' ↔ g⁻¹ x g ∈ Q'(F)`. Let `τ` be a smooth representation of `M''`
  equivalent to `σ ∘ conjugatedLeviHom g hMM`. Then the piece `D.pieceFunctor.obj σ` is
  equivalent to the normalized induction of `τ` along `P''`.

  Proof. When `P' = M`, `fullParabolicLeviJacquetEquiv` identifies the Jacquet module
  `r^M_{P'} σ` with `σ` restricted to `M'(F)`. Restricted along `M'' → M'(F)`, it is
  therefore equivalent to `σ ∘ conjugatedLeviHom` (`Equiv.restrictAlongMonoidHom`), and hence to `τ`.
  `inductionConjugationIsoApp` identifies `i^L_{Q'}` of the pulled back Jacquet module with
  the induction along `P''` of its conjugate by `g`. The normalized induction functor
  applied to the equivalence with `τ` completes the proof.
- `mem_pointImage_q'_iff`, `mem_pointImage_lQ'_iff`, `mem_pointImage_rQ'_iff`: a point
  `w ∈ L(F)` lies in `Q'(F)`, `L'(F)` or `U'(F)` exactly when `z w z⁻¹` lies in `P(F)`, `M(F)`
  or `N(F)`. These are the defining intersections `D.parabolic_eq'`, `D.levi_eq'` and
  `D.radical_eq'` at the level of points.
- `conj_mem_pointImage_q'_iff`, `conj_mem_pointImage_lQ'_iff`,
  `conj_mem_pointImage_rQ'_iff`: with `n₀ = mS z g⁻¹` for `mS ∈ M(F)` and `g ∈ L(F)`, the
  conjugate `g Q'(F) g⁻¹` is the set of `x ∈ L(F)` with `n₀ x n₀⁻¹ ∈ P(F)`; similarly
  `g L'(F) g⁻¹` for `M(F)` and `g U'(F) g⁻¹` for `N(F)`. `mS` normalizes `P(F)`, `M(F)` and
  `N(F)` (the last by `pointImage_le_normalizer`), so it can be absorbed.
- `map_conjugatedLeviHom`: in `G(F)`, `conjugatedLeviHom g hMM x = z (g⁻¹ x g) z⁻¹`. This
  follows from `D.e_apply`, the composite identity `D.φ_comp` and
  `rationalPoints_map_innerIso`.
- `range_le_range_innerIso_of_isIso`: if `P' = M`, then `M ⊆ zLz⁻¹` on every test scheme.
  `D.l'` is then an isomorphism (`isIso_of_isIso_parabolic`), and `D.levi_eq` reduces to this
  inclusion.
- `exists_normalizerPoint_of_torus`: if a maximal split torus `i` of `G` lies in both `M` and
  `L`, there are `mS ∈ M(F)`, `mT ∈ L(F)` and a point `n` of the normalizer of `i` with
  `n = mS z mT⁻¹`. This applies `exists_normalizerPoint_of_commonSplitTorus_two` to the common
  maximal split torus of the datum (`D.t`, `D.targetCommonTorusHom`).
