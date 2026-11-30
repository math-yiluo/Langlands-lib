# Integrality of the Artin and Swan expressions for a group acting on a discrete valuation ring

Module `Langlands.LocalFactor.Ramification.RingConductorIntegrality`, namespace
`Langlands.Ramification`.

## Main results

Let `R` be a discrete valuation ring (`[CommRing R] [IsDomain R] [IsDiscreteValuationRing R]`)
whose residue field is finite (`[Finite (IsLocalRing.ResidueField R)]`), and let `G` be a finite
group acting on `R` by ring automorphisms, faithfully
(`[Group G] [Finite G] [MulSemiringAction G R] [FaithfulSMul G R]`). For every
finite-dimensional complex vector space `V` and every `ρ : Representation ℂ G V`:

```lean
theorem Langlands.Ramification.exists_nat_artinConductor_of_isDiscreteValuationRing
    (ρ : Representation ℂ G V) : ∃ a : ℕ, artinConductor R G ρ = a

theorem Langlands.Ramification.exists_nat_swanConductor_of_isDiscreteValuationRing
    (ρ : Representation ℂ G V) : ∃ s : ℕ, swanConductor R G ρ = s
```

Here `artinConductor R G ρ = ∑_{i ≥ 0} (|G_i| / |G_0|) · codim V^{G_i}` and
`swanConductor R G ρ = ∑_{i ≥ 1} (|G_i| / |G_0|) · codim V^{G_i}` are the Library's rational
expressions (module `Langlands.LocalFactor.Ramification.Conductor`), with
`G_i = lowerGroup R G i` the elements acting trivially on `R / 𝔪^(i+1)`.

This is Serre, *Local Fields*, VI §2, Theorem 1′ and Corollary 1′, in a setting that uses only
the action of `G` on `R`. The typical example is a subgroup of the automorphism group of a finite
extension `L / K` of nonarchimedean local fields, of either characteristic, acting on the integers
of `L`. Nothing in the module depends on the characteristic or on the field `L`.

## Proof

The proof is the one in `Langlands.LocalFactor.Ramification.FiniteIntegralityProof`, which works
for `p`-adic fields. Here it is carried out for the ring action directly, so every step holds for
any `R` and `G` as above.

1. **Induction formula** (`artinConductor_ind`). For a subgroup `S` of `G`, acting on `R` by
   restriction (`Subgroup.mulSemiringAction`), and a finite-dimensional complex representation
   `ψ` of `S`,

   ```
   a_G(Ind_S^G ψ) = dim ψ · a_G(Ind_S^G 1) + [G : S ⊔ G_0] · a_S(ψ).
   ```

   The lower groups of `S` are `S ∩ G_i` (`lowerGroup_subgroupOf`, which holds by definition).
   The proof compares the two sides term by term over the lower groups. Mathlib's
   `Representation.ind` is used for induction. The dimension of the induced representation and of
   its vectors fixed by the normal subgroup `G_i` are given by
   `Langlands.InducedFixedVectors.finrank_ind` and
   `Langlands.InducedFixedVectors.finrank_fixedVectors_ind`
   (`dim (Ind ψ)^{G_i} = [G : S ⊔ G_i] · dim ψ^{S ∩ G_i}`). The remaining identity between the
   orders and indices of `G_i`, `G_0`, `S_i`, `S_0` is the field computation
   `artinConductor_ind_term_identity`. This is Serre's Proposition 4 and its corollary (VI §2).
   Serre proves it with the Artin character; here it follows from the Library's definition as a
   weighted sum of codimensions, as in `Langlands.LocalFactor.Ramification.InductionProof`.
2. **Rank one** (`exists_nat_swanConductor_rankOne`, `exists_nat_artinConductor_rankOne`). For a
   finite group `H` acting faithfully on `R` and a character `χ : H →* ℂˣ`, the Swan expression of
   the one-dimensional representation `LocalClassField.rankOneCharacterRepresentation χ` is the
   sum `∑_i |H_{i+1}| / |H_0| · [χ is nontrivial on H_{i+1}]`
   (`Padic.fixedCodimension_rankOne`, which holds for any group). By
   `Langlands.Ramification.exists_finsum_lowerGroup_indicator_eq_natCast` (module
   `Langlands.LocalFactor.Ramification.HasseArf.CharacterSum`, which rests on the Hasse–Arf
   theorem for the cyclic quotient `H / ker χ`), that sum is a natural number. The theorem needs
   three hypotheses: the maximal ideal of `R` lies over that of the fixed subring
   (`maximalIdeal_fixedSubring_eq_comap`), the residue field of `R` is perfect, and the residue
   extension is separable. The second and third hold because the residue fields are finite
   (`exists_finsum_lowerGroup_indicator_eq_natCast_of_finite_residueField`). The Artin
   expression adds `0` or `1`.
3. **Differences of induced characters** (`exists_int_artinConductor_ind_sub`). For a subgroup
   `S` and characters `χ, χ'` of `S`, the term `dim ψ · a_G(Ind_S^G 1)` of the induction formula
   is the same for both characters (the dimension is `1`). So
   `a_G(Ind_S χ) − a_G(Ind_S χ') = [G : S ⊔ G_0] · (a_S(χ) − a_S(χ'))`, which is an integer.
4. **Brauer** (`exists_int_artinConductor_of_isDiscreteValuationRing`). Let `virtualArtin` be the
   Artin functional `Ramification.artinFunctional` (module
   `Langlands.LocalFactor.Ramification.ConductorFunctional`) composed with the virtual character
   `FiniteRep.virtualCharacter`. It is additive on virtual representations of `G`. On the class of
   a representation it gives the Artin expression (`virtualArtin_ofClassOfRepresentation`, from
   `artinFunctional_character`), and it vanishes on the trivial representation
   (`virtualArtin_one`). Deligne's degree-zero form of Brauer's theorem,
   `FiniteRep.DegreeZeroBrauer.finiteDegreeZeroBrauer`, shows that the virtual representations
   of degree zero form the integral span of the classes
   `virtualInduce S ([oneDimensional χ] − [oneDimensional χ'])`. The functional takes integer
   values on these classes by step 3, so it takes integer values on all of their span. The span
   contains `[ρ] − dim ρ · [1]`, and the functional sends this class to `a_G(ρ)`. So `a_G(ρ)` is an
   integer.
5. **Natural numbers.** The Artin expression is nonnegative (`artinConductor_nonneg`), which
   gives `exists_nat_artinConductor_of_isDiscreteValuationRing`. The Swan expression is the Artin
   expression minus `codim V^{G_0}` (`artinConductor_eq_tame_add_swan`) and is nonnegative
   (`swanConductor_nonneg`), which gives `exists_nat_swanConductor_of_isDiscreteValuationRing`.

## Declarations, in order

- `conductorTerm_eq_sub`: a summand of the Artin expression, with the codimension written as a
  rational difference.
- `artinConductor_ind_term_identity`: the rational identity used for each summand of the
  induction formula.
- `artinConductor_ind` (needs `[IsLocalRing R] [IsNoetherianRing R]`, `G` finite and acting
  faithfully): the induction formula above.
- `exists_finsum_lowerGroup_indicator_eq_natCast_of_finite_residueField`,
  `exists_nat_swanConductor_rankOne`, `exists_nat_artinConductor_rankOne`: rank one.
- `exists_int_artinConductor_ind_sub`: differences of induced characters.
- `virtualArtin`, `virtualArtin_ofClass`, `virtualArtin_ofClassOfRepresentation`,
  `virtualArtin_one`: the functional on virtual representations.
- `exists_int_artinConductor_of_isDiscreteValuationRing`,
  `exists_nat_artinConductor_of_isDiscreteValuationRing`,
  `exists_nat_swanConductor_of_isDiscreteValuationRing`: the main results.

## Relation to the Library

For finite Galois extensions of `p`-adic fields, the same integrality on the Library's `p`-adic
finite-level structure is `Langlands.Ramification.Padic.finiteGaloisConductorIntegrality`
(`Langlands.LocalFactor.Ramification.FiniteIntegralityProof`). Its induction step
`Langlands.Ramification.Padic.finiteGaloisInducedConductor`
(`Langlands.LocalFactor.Ramification.InductionProof`) is stated for Galois groups of `p`-adic
extensions and their subextensions. The present module replaces it with `artinConductor_ind`,
stated for subgroups of a group acting on a ring. `Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof` applies
the main result to the inertia group of a finite extension of an arbitrary nonarchimedean local
field.

## Sources

Serre, *Local Fields* (1979), Chapter VI §2 (literature ID `serre-1979-local-fields`):
Theorem 1′ (printed page 99) and Corollary 1′ (pages 100–101) give the integrality and the weighted
codimension sum. Proposition 4 with its corollary (page 101) is the induction formula. The proof of
Theorem 1′ (page 102) reduces to induced characters by Brauer's theorem. Deligne, *Les constantes
des équations fonctionnelles des fonctions L* (1973) (literature ID
`deligne-1973-local-constants`), Proposition 1.5 (printed page 510), is the degree-zero form of
Brauer's theorem. With it, the term `dim ψ · a(Ind 1)` of the induction formula cancels.
