# Unipotent radicals of two minimal parabolics in relative rank one

Module `Langlands.GroupScheme.Rational.RankOneMinimalParabolicRadicals`, namespace
`Langlands.GroupScheme`.

Throughout, `k` is a field and `G` a group scheme over `Spec k`.

## Declarations

- `IsSplitTorus.exists_forall_eq_zsmul_of_finrank_eq_one`: if `T` is a split torus whose
  character lattice has `Module.finrank ℤ (characterLattice T) = 1`, there is a character `e`
  such that every character of `T` is `c • e` for an integer `c`.
- `IsMaximalSplitTorus.finrank_characterLattice_eq`: for `G` connected reductive, two maximal
  split tori `i : T ⟶ G` and `i' : T' ⟶ G` have character lattices of equal `ℤ`-rank.
- `IsParabolicSubgroup.exists_isUnipotentRadical`: for `G` connected reductive, every parabolic
  subgroup `j : P ⟶ G` has a unipotent radical, that is, some `r : U ⟶ P` with
  `IsUnipotentRadical r`.
- `IsMinimalParabolicSubgroup.range_unipotentRadical_inf_eq_bot_of_finrank_eq_one`: let `G` be
  connected reductive and suppose some maximal split torus `i₀ : T₀ ⟶ G` has
  `Module.finrank ℤ (characterLattice T₀) = 1`. Let `j₁ : P₁ ⟶ G` and `j₂ : P₂ ⟶ G` be minimal
  parabolic subgroups (`IsMinimalParabolicSubgroup`) with
  `SubgroupFunctor.range j₁ ≠ SubgroupFunctor.range j₂`, and let `r₁ : U₁ ⟶ P₁`,
  `r₂ : U₂ ⟶ P₂` satisfy `IsUnipotentRadical`. Then
  `SubgroupFunctor.range (r₁ ≫ j₁) ⊓ SubgroupFunctor.range (r₂ ≫ j₂) = ⊥`: on every test
  scheme, the only common point of the two unipotent radicals is the identity.

The last result is the group-theoretic content of the fact that, in a reductive group of
relative rank one, two distinct minimal parabolic subgroups are opposite and the unipotent
radical of each meets the other only in the identity (Borel–Tits, *Groupes réductifs*,
Theorem 4.15 and Proposition 4.10). The Lean proof below uses dynamic parabolics and does not
follow Borel–Tits.

## Proofs

*Rank-one lattices.* A split torus is isomorphic to a split torus `𝔾_m^I` with `I` finite, so
its character lattice is isomorphic to `I → ℤ` and is a finite free `ℤ`-module (as in the proof
of `IsSplitTorus.finite_characterLattice`). A basis indexed by `Fin 1`
(`Module.finBasisOfFinrankEq`) gives the generator `e`, and the expansion of a character in this
basis writes it as an integer multiple of `e`.

*Equal ranks.* The first clause of `maximalSplitTorusConjugacy` gives a group isomorphism
`T ≅ T'`; `characterLattice.congr` of the induced isomorphism of commutative group schemes is
an additive isomorphism of character lattices, which preserves `finrank`.

*Existence of a radical.* By `parabolicDynamic`, the image of `j` is a dynamic parabolic
`Dynamic.parabolic χ`, represented by `j`. The dynamic unipotent subgroup is represented by
`Dynamic.Affine.unipotentHom χ`, whose image lies in `Dynamic.parabolic χ`, so it lifts through
`j` (`IsRepresentedBy.liftOfLE`). By `dynamicGeometricUnipotentRadical` the lift is a geometric
unipotent radical, hence a unipotent radical. This is the construction used in the proof of
`AffineWeilParabolicRadicalTransport.isRepresentedBy_unipotent_of_isUnipotentRadical`.

*Trivial intersection.* The proof proceeds in four steps.

1. `parabolicIntersectionSplitTorus` gives a maximal split torus `i : T ⟶ G` factoring through
   both `j₁` and `j₂`. By `IsParabolicFunctor.exists_fixedTorusCocharacter` there are
   cocharacters `ν₁`, `ν₂` of `T` with
   `Dynamic.parabolic (groupHom νₘ ≫ i) = SubgroupFunctor.range jₘ` for `m = 1, 2`.
2. By `IsMaximalSplitTorus.finrank_characterLattice_eq` and the hypothesis on `T₀`, the lattice
   of `T` has rank one; let `e` be a generator. For a character `c • e`, the pairing with a
   cocharacter `ν` is `c * ⟨e, ν⟩`. Put `s₁ = ⟨e, ν₁⟩` and `s₂ = ⟨e, ν₂⟩`.
   The root-sign criterion `RelativeRoot.parabolic_le_iff_nonnegative_rootSupport` (applied with
   `dynamicConnected`) says `P(ζ) ≤ P(η)` exactly when every relative root that pairs
   nonnegatively with `ζ` pairs nonnegatively with `η`. Three cases:
   - if `s₁ = 0`, every root pairs to zero with `ν₁`, so `P(ν₂) ≤ P(ν₁)`; minimality of `j₁`
     makes the two images equal, contradicting the hypothesis;
   - if `s₁ ≠ 0` and `0 ≤ s₁ * s₂`, then `0 ≤ c * s₁` implies `0 ≤ c * s₂` (multiply by
     `s₁ * s₂` and divide by `s₁ ^ 2 > 0`, done by `nlinarith`), so `P(ν₁) ≤ P(ν₂)`; minimality
     of `j₂` again gives a contradiction;
   - otherwise `s₁ * s₂ < 0`, and `0 ≤ c * s₁` implies `c * s₂ ≤ 0`, so
     `P(ν₁) ≤ P(-ν₂)`.
3. Since `jₘ` represents `P(νₘ)`,
   `AffineWeilParabolicRadicalTransport.isRepresentedBy_unipotent_of_isUnipotentRadical`
   identifies `SubgroupFunctor.range (rₘ ≫ jₘ)` with `Dynamic.unipotent (groupHom νₘ ≫ i)`.
4. By `groupHom_neg_comp_eq_oppositeCocharacter`, `groupHom ν₂ ≫ i` is the opposite of
   `χ = groupHom (-ν₂) ≫ i`. A common point of `U(ν₁)` and `U(ν₂)` lies in
   `P(ν₁) ≤ P(χ)` (by `Dynamic.unipotent_le_parabolic` and step 2) and in
   `U(oppositeCocharacter χ)`; `Dynamic.opposite_unipotent_inf_parabolic` says these meet
   trivially. The comparison is made test scheme by test scheme, since `SubgroupFunctor` carries
   a partial order with pointwise `⊓` and `⊥` and not a lattice structure.

The argument needs no separate treatment of a group without relative roots.

## Sources

- Armand Borel and Jacques Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965),
  `borel-tits-1965-groupes-reductifs`: Proposition 4.10 (opposite parabolic subgroups,
  `P ∩ R_u(P') = {e}`) and Theorem 4.15 (parabolic subgroups containing a maximal split torus
  and orderings of the relative roots), for the mathematical background of the last result.
