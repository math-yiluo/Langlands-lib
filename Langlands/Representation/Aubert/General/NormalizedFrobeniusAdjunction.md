# Frobenius reciprocity as an adjunction, at every carrier universe

Let `G : Type u` be a locally compact nonarchimedean group and `P = M ⋉ U` a
semidirect decomposition of subgroups (`IsSemidirectDecomposition P M U`), with
`U` closed and unimodular (`IsUnimodularModulus U hU`: the Haar modulus of
conjugation by `U` on `U` is trivial). The module
`Langlands.Representation.Aubert.General.NormalizedFrobenius` proves Frobenius
reciprocity
`Hom_G(π, i_P τ) ≃ Hom_M(r_P π, τ)` as a linear equivalence for representations
whose carriers lie in the group universe `u`. This module proves the same
equivalence for carriers in every universe `max u w`, and shows that it is natural
in both variables. It assembles the result into an adjunction
`r_P ⊣ i_P` of functors between `SmoothRep.{0, u, max u w} ℂ G` and
`SmoothRep.{0, u, max u w} ℂ M`. Here `i_P` is the published
`normalizedInductionFunctor` (smooth induction twisted by the positive half
modulus), and `r_P` is the published `jacquetFunctor` (`U`-coinvariants twisted by
the inverse half modulus). This is the trivial-character case of Bernstein and
Zelevinsky, *Induced representations of reductive p-adic groups I* (1977),
§1.9(b), p. 445.

Every declaration lies in the namespace
`Langlands.Aubert.General.FrobeniusAdjunction`.

## The equivalence at carrier universe `max u w`

`jacquetMk_parabolic`, `inducing_unipotent_apply`, `frobeniusDescend`,
`frobeniusAscend`, `frobeniusDescentEquiv`, `homIntertwiningEquiv` and
`normalizedFrobeniusEquiv` are the declarations of the same names in
`NormalizedFrobenius`. They have the same statements and the same proofs, with the
carrier universe `u` replaced by `max u w`. The universe-free identity
`closedInverseHalf_mul_closedHalf` is used from `NormalizedFrobenius`.
The proof of `normalizedFrobeniusEquiv` evaluates an intertwiner into the induced
representation at `1` (`Induction.smoothFrobeniusEquiv`). The resulting
`P`-intertwiner kills the `U`-relations because the Levi projection and the half
modulus are trivial on `U`. `frobeniusDescentEquiv` factors it through the
`U`-coinvariants, where the two half-modulus characters on `M` cancel.

## Naturality and the adjunction

`normalizedFrobeniusEquiv_comp_left` proves
`normalizedFrobeniusEquiv π' τ (f ≫ φ) = r_P.map f ≫ normalizedFrobeniusEquiv π τ φ`
for `f : π' ⟶ π`. `normalizedFrobeniusEquiv_comp_right` proves
`normalizedFrobeniusEquiv π τ' (φ ≫ i_P.map g) = normalizedFrobeniusEquiv π τ φ ≫ g`
for `g : τ ⟶ τ'`. Both sides are maps out of the coinvariants, so it suffices to
compare them on classes of vectors, where both send `v` to the value of the
relevant induced function at `1`.

`normalizedFrobeniusAdjunction dP hU hδ : jacquetFunctor dP hU ⊣
normalizedInductionFunctor dP hU` is Mathlib's `Adjunction.mkOfHomEquiv` applied to
the inverse of `normalizedFrobeniusEquiv`. The first naturality lemma is the
required left naturality. Right naturality follows from the second lemma after
applying the injective map `normalizedFrobeniusEquiv`.

For connected reductive groups over a nonarchimedean local field, carriers are
usually taken in `Type (max (u + 1) v)`. This is the case `w = max (u + 1) v`,
since `max u (max (u + 1) v) = max (u + 1) v`. Unimodularity of standard
unipotent radicals is `standardUnipotent_isUnimodular_of_standardCocharacterStatement`,
and that of dynamic unipotent subgroups is `dynamicUnipotent_isUnimodular`.
