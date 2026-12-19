# The absolute value of a centralizer character on a dynamic parabolic

Module `Langlands.GroupScheme.Dynamic.ParabolicCharacterWeight`.

## Setting

`F` is a nonarchimedean local field, `G` an affine group scheme over `F`, and `ν : 𝔾_m ⟶ G` a
cocharacter. `iP : P ⟶ G` represents the dynamic parabolic `P_G(ν)` and `iZ : Z ⟶ G` the dynamic
centralizer `Z_G(ν)`. The groups of `F`-points carry the canonical topology
`rationalPointTopology`. `|·|_F` is `LocalField.residueNormalizedAbsoluteValue`, the absolute
value normalized by the cardinality of the residue field.

## Result

`exists_parabolicCharacterWeight`: for a rational character `ψ` of `Z` and a subgroup `K` of
`G(F)` that is compact, there is a group homomorphism `wt : P(F) → ℝ` such that

1. `wt p = |ψ(z)|_F` whenever `p ∈ P(F)` and `z ∈ Z(F)` have the same image in `G(F)`;
2. `wt p = 1` whenever the image of `p` in `G(F)` lies in `K`;
3. `wt p = 1` whenever, for some cocharacter `τ : 𝔾_m ⟶ P`, the image of `p` in `G(F)` lies in
   the `F`-points of the dynamic unipotent subgroup `U_G(τ ≫ iP)`.

This is the standard fact that a character of a Levi factor `Z` extends to the parabolic `P`
through the projection `P → Z` with kernel the unipotent radical, and that the absolute value of
a rational character is trivial on compact subgroups. Item 3 is stated for every cocharacter of
`P`, not only for `ν`: a rational character of `P` is trivial on the unipotent subgroup of any
cocharacter of `P`.

## Proof

The witness is `wt p = |χ_P(p)|_F` for the rational character `χ_P = ψ ∘ limitGroupHom` of `P`,
where `limitGroupHom : P ⟶ Z` is the limit at zero `p ↦ lim_{t→0} ν(t) p ν(t)⁻¹`.

1. Since `iP` is a monomorphism and `centralizerToParabolic ≫ iP = iZ`, a point `p` with the
   same image as `z` is the image of `z` under `centralizerToParabolic : Z ⟶ P`. As
   `centralizerToParabolic ≫ limitGroupHom = 𝟙 Z`, `χ_P(p) = ψ(z)`.
2. A represented dynamic parabolic of an affine group is a closed subgroup
   (`Affine.isClosedSubgroup_of_isRepresentedBy_parabolic`), so `iP` induces a closed embedding
   `P(F) → G(F)` (`isClosedEmbedding_rationalPointMap`). The preimage of `K` is therefore a
   compact subgroup of `P(F)`, hence contained in the common kernel of the absolute values of all
   rational characters of `P` (`Plancherel.compactSubgroup_le_rationalCommonNormKernel`).
3. Membership of `iP(p)` in `U_G(τ ≫ iP)` says that `τ(t) iP(p) τ(t)⁻¹ → 1` as `t → 0`. Since
   `iP` is a closed subgroup, the limit exists already in `P` (`hasLimit_comp_hom_iff`). A
   homomorphism to the separated commutative group `𝔾_m` takes the same value at a point and at
   its limit (`comp_eq_comp_of_hasLimit_to_commutative`), so `χ_P(p) = χ_P(1) = 1`.
