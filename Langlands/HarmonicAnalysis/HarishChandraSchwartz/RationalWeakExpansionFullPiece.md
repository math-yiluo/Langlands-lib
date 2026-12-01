# Full geometric-lemma pieces of standard parabolics as lower induced representations

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFullPiece`,
namespace `Langlands.HarishChandraSchwartz.WeakExpansion`. This is derived internal content
for the proof of Waldspurger's Proposition V.1.1 (*La formule de Plancherel pour les groupes
p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), printed p. 289;
`waldspurger-2003-plancherel`). For a tempered inducing representation, Lemma III.3.3
(printed p. 268) filters the unitary part of the Jacquet module, with graded pieces
`I^{M'}_{M'∩s·P}(s π^w_{M∩s⁻¹·P'})`. For Weyl elements `s` with `s·M ⊂ M'` the inner Jacquet
radical is trivial. For square-integrable `ω` these pieces are then the representations
`I^{M'}_{M'∩s·P}(sω)` of the proof of V.1.1, which are also the corresponding pieces of the
ordinary geometric lemma (Waldspurger I.3, printed p. 244; Renard, *Représentations des groupes
réductifs p-adiques*, VI.5.1, printed pp. 161–162). The module connects the Library's two
descriptions of these representations:

- a full piece of the represented ordinary geometric lemma (Renard VI.5.1),
  `D.pieceFunctor.obj σ` for a `GeometricLemmaIntersectionDatum` `D` with `D.p'` an
  isomorphism;
- the lower induced representation `lowerInducedRepresentation` of the module
  `RationalWeakExpansionLowerInducedRegular`.

## Membership lemmas

- `mem_comap_comap_innerIso_inv_iff`: a point `x` of `H` lies in the preimage under
  `j : H ⟶ G` of `n S n⁻¹` (written `(S.comap (Int n)⁻¹).comap j`) exactly when
  `n⁻¹ j(x) n ∈ S(F)`.
- `pointImage_eq_of_isRepresentedBy`: if `j` represents the subgroup functor `S`, the point
  image of `j` is `S(F)`.
- `innerIso_inv_inv`: `Int(g⁻¹)⁻¹ = Int(g)`.

## The theorem

`exists_lowerInducedRepresentation_equiv_fullPiece`. The setting is that of
`LowerInducedRegularStatement`. `G` is connected reductive over a nonarchimedean local field
`F`, with a maximal split torus `i` and a generic cocharacter `ν`. `I` and `I'` are sets of
simple roots, `P = P_I = MN` and `Q = P_{I'} = M'U'` are the standard parabolics, and
`ζ` is a standard cocharacter for `I`. Let:

- `π` be an irreducible admissible representation of `M(F) = standardLeviPoints i ν
  (rootSet i ν I)`;
- `χ` be a unitary unramified character, with `π ⊗ χ` the representative
  `unitaryOrbitTwistRepresentative`;
- `z ∈ G(F)` and `D` a `GeometricLemmaIntersectionDatum` at `z` for the standard
  parabolic triples of `I` and `I'`, with `D.p'` an isomorphism.

Then there is a point `n` of the normalizer of `i`, with
`hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I')`, such that:

- `n⁻¹ ∈ P(F) z Q(F)`, given as `n⁻¹ = a z b` with `a ∈ P(F)` and `b ∈ Q(F)`;
- the piece `D.pieceFunctor.obj` of the pullback of `π ⊗ χ` to the points of the Levi
  scheme (along `leviRationalPointHomeomorph`) is equivalent to
  `lowerInducedRepresentation hG hi hν I I' hζ n hn π χ`, which is
  `I^{M'}_{M'∩n·P}(n(π ⊗ χ))`.

## Proof

The maximal split torus `i` lies in both Levis (`Standard.leviTorusHom_comp`). So
`exists_normalizerPoint_of_torus` (module `FullPieceConjugatedInduction`) gives
`mS ∈ M(F)`, `mT ∈ M'(F)` and a normalizer point `n₀ = mS z mT⁻¹`. Take `n = n₀⁻¹`. Then
`n⁻¹ = mS z mT⁻¹` lies in `P(F) z Q(F)`.

*The conjugated Levi.* Since `P' = M`, `range_le_range_innerIso_of_isIso` gives
`M ⊆ zM'z⁻¹` on every test scheme. Conjugating by `mS ∈ M` and `mT⁻¹ ∈ M'` does not change
`M` or `M'` (`SubgroupFunctor.comap_innerIso_hom_eq_of_mem`). Hence
`n M n⁻¹ = n₀⁻¹ M n₀ ⊆ M'`, which is `hn`.

*The dynamic subgroups.* `lowerCocharacter_dynamic` describes the dynamic parabolic, Levi
and radical of the lower cocharacter `lowerCocharacter … ζ n` inside `M'`. They are the
preimages in `M'` of the conjugates by `n` of `P`, `M` and `N`. By
`mem_comap_comap_innerIso_inv_iff` and the lemmas `conj_mem_pointImage_q'_iff`,
`conj_mem_pointImage_lQ'_iff` and `conj_mem_pointImage_rQ'_iff` of
`FullPieceConjugatedInduction`, a point `x ∈ M'(F)` lies in them exactly when
`mT⁻¹ x mT` lies in `Q'(F)`, `L'(F)` or `U'(F)` respectively. So the dynamic decomposition
`decomposition (lowerCocharacter … ζ n)` is the conjugate by `mT` of the decomposition
`Q' = L'U'` of the datum.

*The intertwiner.* Let `e = lowerLeviConjugation … n hn : M(F) ≃ (n M n⁻¹)(F)`. In `G(F)`,
`e⁻¹(x) = n⁻¹ x n = mS z mT⁻¹ x mT z⁻¹ mS⁻¹`. By `map_conjugatedLeviHom` this is
`mS · conjugatedLeviHom mT (x) · mS⁻¹`. Therefore `Representation.equivCompOfConj` with
`g₀ = mS` gives an equivalence between `π ⊗ χ` restricted along `conjugatedLeviHom mT` and
the restriction along `e⁻¹`. The latter is `lowerTwistedRepresentation … n hn π χ`.

`nonempty_pieceFunctor_equiv_of_isIso`, applied with `g = mT`, the dynamic decomposition
(its radical is closed by `radical_isClosed`) and this equivalence, identifies the piece
with the normalized induction of `lowerTwistedRepresentation` along the dynamic
decomposition. That induction is `lowerInducedRepresentation`.
