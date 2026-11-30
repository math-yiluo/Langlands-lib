import Langlands.LocalFactor.Ramification.InductionProof
import Langlands.LocalFactor.Ramification.Herbrand.CharacterExponentIntegrality
import Langlands.LocalFactor.Ramification.ConductorFunctional
import Langlands.Representation.Finite.DegreeZeroBrauerProof
import Langlands.Representation.Finite.InductionTransport

/-!
# Integrality of the Artin and Swan expressions for a group acting on a discrete valuation ring

Let `G` be a finite group acting faithfully on a discrete valuation ring `R` with finite residue
field, for instance a subgroup of the automorphism group of a finite extension of local fields
acting on its ring of integers. For every finite-dimensional complex representation `ρ` of `G`,
the Artin and Swan expressions `artinConductor R G ρ` and `swanConductor R G ρ` are natural
numbers (`exists_nat_artinConductor_of_isDiscreteValuationRing`,
`exists_nat_swanConductor_of_isDiscreteValuationRing`). This is Serre, *Local Fields*, VI §2,
Theorem 1′, in the setting of the ring action alone.

The proof is Deligne's: the Artin expression is a linear functional of the character
(`artinFunctional_character`), Deligne's degree-zero form of Brauer's theorem
(`FiniteRep.DegreeZeroBrauer.finiteDegreeZeroBrauer`) writes `[ρ] − dim ρ · [1]` as an integral
combination of differences `Ind_S χ − Ind_S χ'` of induced characters of subgroups, and on these
the functional takes integer values:

* the induction formula `artinConductor_ind` gives
  `a_G(Ind_S ψ) = dim ψ · a_G(Ind_S 1) + [G : S G_0] · a_S(ψ)`, where `S` acts on `R` by
  restriction and its lower groups are `S ∩ G_i` (Serre, VI §2, Proposition 4 and its
  corollary, here computed term by term from the fixed vectors of induced representations);
* the Artin and Swan expressions of a character of any subgroup are natural numbers
  (`exists_nat_artinConductor_rankOne`, `exists_nat_swanConductor_rankOne`), by the theorem
  `exists_finsum_lowerGroup_indicator_eq_natCast`, which rests on the Hasse–Arf theorem.

The Swan expression is the Artin expression minus the codimension of the `G_0`-invariants.
-/

noncomputable section

namespace Langlands.Ramification

open Module FiniteRep IsLocalRing Langlands.InducedFixedVectors

universe uR uG uV uW

section Sub

variable {R : Type uR} [CommRing R] [IsLocalRing R] {G : Type uG} [Group G]
  [MulSemiringAction G R] {k : Type*} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- A summand of the Artin expression with the codimension written as a rational difference. -/
theorem conductorTerm_eq_sub (ρ : Representation k G V) (i : ℕ) :
    conductorTerm R G ρ i =
      (Nat.card (lowerGroup R G i) : ℚ) / Nat.card (lowerGroup R G 0) *
        ((finrank k V : ℚ) - finrank k (fixedVectors ρ (lowerGroup R G i))) := by
  rw [conductorTerm, fixedCodimension, Nat.cast_sub (Submodule.finrank_le _)]

end Sub

/-! ### The induction formula -/

section Induction

/-- The rational identity behind each summand of the induction formula. Here `gi`, `g0`, `si`,
`s0` are the orders of `G_i`, `G_0`, `S_i`, `S_0`, the numbers `A`, `B`, `C`, `D` the indices
`[S : S_i]`, `[G : G_i]`, `[G : G_0]`, `[S : S_0]`, `I = [G : S G_i]` and `f = [G : S G_0]`. -/
theorem artinConductor_ind_term_identity {gi g0 si s0 d n r I f A B C D nG nS : ℚ}
    (hA : A ≠ 0) (hD : D ≠ 0) (hg0 : g0 ≠ 0) (hs0 : s0 ≠ 0)
    (r1 : A * I = B) (r2 : B * gi = nG) (r3 : A * si = nS) (r4 : C * g0 = nG)
    (r5 : D * s0 = nS) (r6 : D * f = C) :
    gi / g0 * (r * d - I * n) =
      d * (gi / g0 * (r * 1 - I * 1)) + f * (si / s0 * (d - n)) := by
  have hprod : A * D * (gi * I * s0 - f * si * g0) = 0 := by
    linear_combination gi * D * s0 * r1 + D * s0 * r2 + nG * r5 - A * si * g0 * r6 -
      C * g0 * r3 - nS * r4
  have hdiff : gi * I * s0 - f * si * g0 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h (mul_ne_zero hA hD)
    · exact h
  have key : gi / g0 * I = f * (si / s0) := by
    field_simp
    linear_combination hdiff
  linear_combination (d - n) * key

variable {R : Type uR} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {G : Type uG} [Group G] [Finite G] [MulSemiringAction G R] [FaithfulSMul G R]

/-- **Induction formula.** For a subgroup `S` of `G`, acting on `R` by restriction, and a
finite-dimensional complex representation `ψ` of `S`, the Artin expression of `Ind_S^G ψ` is
`dim ψ` times that of `Ind_S^G 1` plus `[G : S G_0]` times the Artin expression of `ψ` for
`S` (Serre, *Local Fields*, VI §2, Proposition 4, Corollary). -/
theorem artinConductor_ind (S : Subgroup G) {W : Type uW} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ψ : Representation ℂ S W) :
    artinConductor R G (Representation.ind S.subtype ψ) =
      (finrank ℂ W : ℚ) *
          artinConductor R G (Representation.ind S.subtype (Representation.trivial ℂ S ℂ)) +
        ((S ⊔ lowerGroup R G 0).index : ℚ) * artinConductor R S ψ := by
  classical
  have hφ : Function.Injective S.subtype := Subtype.val_injective
  obtain ⟨b, hb⟩ := exists_lowerGroup_eq_bot R G
  have hb' : ∀ i ≥ b, lowerGroup R S i = ⊥ := by
    intro i hi
    rw [← lowerGroup_subgroupOf, hb i hi, Subgroup.bot_subgroupOf]
  have hcomap (i : ℕ) : (lowerGroup R G i).comap S.subtype = lowerGroup R S i := rfl
  have hidx (i : ℕ) : ((lowerGroup R S i).index : ℚ) * (S ⊔ lowerGroup R G i).index =
      (lowerGroup R G i).index := by
    rw [← hcomap, Subgroup.index_comap, Subgroup.range_subtype,
      ← Subgroup.relIndex_sup_right]
    exact_mod_cast Subgroup.relIndex_mul_index le_sup_right
  rw [artinConductor_eq_sum_range R G _ b hb, artinConductor_eq_sum_range R G _ b hb,
    artinConductor_eq_sum_range R S ψ b hb', Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conductorTerm_eq_sub]
  rw [finrank_ind hφ, finrank_ind hφ, finrank_fixedVectors_ind hφ,
    finrank_fixedVectors_ind hφ, hcomap, fixedVectors_trivial, finrank_top,
    Module.finrank_self, Subgroup.range_subtype]
  have r2 : ((lowerGroup R G i).index : ℚ) * Nat.card (lowerGroup R G i) = Nat.card G := by
    exact_mod_cast Subgroup.index_mul_card _
  have r3 : ((lowerGroup R S i).index : ℚ) * Nat.card (lowerGroup R S i) = Nat.card S := by
    exact_mod_cast Subgroup.index_mul_card _
  have r4 : ((lowerGroup R G 0).index : ℚ) * Nat.card (lowerGroup R G 0) = Nat.card G := by
    exact_mod_cast Subgroup.index_mul_card _
  have r5 : ((lowerGroup R S 0).index : ℚ) * Nat.card (lowerGroup R S 0) = Nat.card S := by
    exact_mod_cast Subgroup.index_mul_card _
  have hA : ((lowerGroup R S i).index : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hD : ((lowerGroup R S 0).index : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hg0 : (Nat.card (lowerGroup R G 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs0 : (Nat.card (lowerGroup R S 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  push_cast
  exact artinConductor_ind_term_identity hA hD hg0 hs0 (hidx i) r2 r3 r4 r5 (hidx 0)

end Induction

/-! ### Rank one -/

section RankOne

variable {R : Type uR} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)]
  {H : Type uG} [Group H] [Finite H] [MulSemiringAction H R] [FaithfulSMul H R]

open scoped Classical in
/-- The Hasse–Arf sum of a character is a natural number, for a finite group acting faithfully
on a discrete valuation ring with finite residue field: the hypotheses of
`exists_finsum_lowerGroup_indicator_eq_natCast` hold. -/
theorem exists_finsum_lowerGroup_indicator_eq_natCast_of_finite_residueField (χ : H →* ℂˣ) :
    ∃ m : ℕ, ∑ᶠ i : ℕ, (Nat.card (lowerGroup R H (i + 1)) : ℚ) /
        (Nat.card (lowerGroup R H 0) : ℚ) *
          (if ∀ σ ∈ lowerGroup R H (i + 1), χ σ = 1 then 0 else 1) = m := by
  have _ : (maximalIdeal R).LiesOver (maximalIdeal (FixedPoints.subring R H)) :=
    ⟨maximalIdeal_fixedSubring_eq_comap⟩
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  let _ : Field (FixedPoints.subring R H ⧸ maximalIdeal (FixedPoints.subring R H)) :=
    Ideal.Quotient.field _
  have _ : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
  have _ : Finite (FixedPoints.subring R H ⧸ maximalIdeal (FixedPoints.subring R H)) :=
    Finite.of_injective (algebraMap _ (R ⧸ maximalIdeal R))
      (algebraMap (FixedPoints.subring R H ⧸ maximalIdeal (FixedPoints.subring R H))
        (R ⧸ maximalIdeal R)).injective
  exact exists_finsum_lowerGroup_indicator_eq_natCast χ

/-- **The Swan expression of a character is a natural number.** -/
theorem exists_nat_swanConductor_rankOne (χ : H →* ℂˣ) :
    ∃ s : ℕ, swanConductor R H (LocalClassField.rankOneCharacterRepresentation χ) = s := by
  classical
  obtain ⟨m, hm⟩ := exists_finsum_lowerGroup_indicator_eq_natCast_of_finite_residueField
    (R := R) χ
  refine ⟨m, ?_⟩
  rw [swanConductor_eq_finsum, ← hm]
  refine finsum_congr fun i => ?_
  rw [conductorTerm, Padic.fixedCodimension_rankOne]
  split_ifs <;> simp

/-- **The Artin expression of a character is a natural number**: it is the Swan expression
plus `0` or `1`. -/
theorem exists_nat_artinConductor_rankOne (χ : H →* ℂˣ) :
    ∃ a : ℕ, artinConductor R H (LocalClassField.rankOneCharacterRepresentation χ) = a := by
  classical
  obtain ⟨s, hs⟩ := exists_nat_swanConductor_rankOne (R := R) χ
  refine ⟨(if ∀ h ∈ lowerGroup R H 0, χ h = 1 then 0 else 1) + s, ?_⟩
  rw [artinConductor_eq_tame_add_swan, hs, Padic.fixedCodimension_rankOne, Nat.cast_add]

end RankOne

/-! ### Integrality -/

section Integrality

variable {R : Type uR} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)]
  {G : Type uG} [Group G] [Finite G] [MulSemiringAction G R] [FaithfulSMul G R]

/-- **The difference of two induced characters has an integral Artin expression.** For a
subgroup `S` and characters `χ, χ'` of `S`, the difference is `[G : S G_0]` times the difference
of the Artin expressions of `χ` and `χ'` for `S`, which are natural numbers. -/
theorem exists_int_artinConductor_ind_sub (S : Subgroup G) (χ χ' : S →* ℂˣ) :
    ∃ z : ℤ,
      artinConductor R G (Representation.ind S.subtype (oneDimensional χ).ρ) -
        artinConductor R G (Representation.ind S.subtype (oneDimensional χ').ρ) = z := by
  obtain ⟨a, ha⟩ := exists_nat_artinConductor_rankOne (R := R) (H := S) χ
  obtain ⟨a', ha'⟩ := exists_nat_artinConductor_rankOne (R := R) (H := S) χ'
  refine ⟨(S ⊔ lowerGroup R G 0).index * ((a : ℤ) - a'), ?_⟩
  rw [artinConductor_ind S (oneDimensional χ).ρ, artinConductor_ind S (oneDimensional χ').ρ,
    artinConductor_equiv R S (oneDimensionalEquiv χ),
    artinConductor_equiv R S (oneDimensionalEquiv χ'), oneDimensional_finrank,
    oneDimensional_finrank]
  change _ + _ * artinConductor R S (LocalClassField.rankOneCharacterRepresentation χ) -
    (_ + _ * artinConductor R S (LocalClassField.rankOneCharacterRepresentation χ')) = _
  rw [ha, ha']
  push_cast
  ring

/-- The Artin functional of the action, on virtual representations of `G`. -/
def virtualArtin [Fintype G] : VirtualRep ℂ G →+ ℂ :=
  (artinFunctional R G).toAddMonoidHom.comp
    (virtualCharacter (k := ℂ) (G := G)).toAddMonoidHom

omit [Finite (ResidueField R)] [Finite G] [FaithfulSMul G R] in
theorem virtualArtin_ofClass [Fintype G] (a : RepClass ℂ G) :
    virtualArtin (R := R) (ofClass a) = artinFunctional R G (character a) := by
  change artinFunctional R G (virtualCharacter (k := ℂ) (G := G) (ofClass a)) = _
  rw [virtualCharacter_ofClass]

omit [Finite (ResidueField R)] in
/-- On the class of a representation, the functional is its Artin expression. -/
theorem virtualArtin_ofClassOfRepresentation [Fintype G] {W : Type uV} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W) :
    virtualArtin (R := R) (ofClass (classOfRepresentation σ)) =
      ((artinConductor R G σ : ℚ) : ℂ) := by
  rw [virtualArtin_ofClass, character_classOfRepresentation]
  exact artinFunctional_character R G σ

omit [Finite (ResidueField R)] [Finite G] [FaithfulSMul G R] in
/-- The functional vanishes on the trivial representation. -/
theorem virtualArtin_one [Fintype G] :
    virtualArtin (R := R) (ofClass (classOf (oneDimensional (1 : G →* ℂˣ)))) = 0 := by
  rw [virtualArtin_ofClass, character_classOf]
  have h : (oneDimensional (1 : G →* ℂˣ)).character = fun _ => (1 : ℂ) := by
    funext g
    rw [character_oneDimensional]
    rfl
  rw [h, artinFunctional_const]

/-- **The Artin expression is an integer.** -/
theorem exists_int_artinConductor_of_isDiscreteValuationRing {V : Type uV} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ z : ℤ, artinConductor R G ρ = z := by
  classical
  let := Fintype.ofFinite G
  let integral : AddSubgroup (VirtualRep ℂ G) :=
    (Int.castAddHom ℂ).range.comap (virtualArtin (R := R))
  have hGen : degreeZeroBrauerGenerators G ⊆
      (integral.toIntSubmodule : Set (VirtualRep ℂ G)) := by
    rintro _ ⟨S, χ, χ', rfl⟩
    obtain ⟨z, hz⟩ := exists_int_artinConductor_ind_sub (R := R) S χ χ'
    refine ⟨z, ?_⟩
    change (z : ℂ) = virtualArtin (R := R) (virtualInduce S
      (ofClass (classOf (oneDimensional χ)) - ofClass (classOf (oneDimensional χ'))))
    rw [map_sub, virtualInduce, virtualMap_ofClass, virtualMap_ofClass, map_sub]
    change (z : ℂ) =
      virtualArtin (R := R) (ofClass (classOfRepresentation
        (Representation.ind S.subtype (oneDimensional χ).ρ))) -
      virtualArtin (R := R) (ofClass (classOfRepresentation
        (Representation.ind S.subtype (oneDimensional χ').ρ)))
    rw [virtualArtin_ofClassOfRepresentation, virtualArtin_ofClassOfRepresentation,
      ← Rat.cast_sub, hz, Rat.cast_intCast]
  have hdeg : ofClass (classOfRepresentation ρ) -
      (finrank ℂ V : ℤ) • ofClass (classOf (oneDimensional (1 : G →* ℂˣ))) ∈
        degreeZeroVirtualReps G := by
    refine LinearMap.mem_ker.mpr ?_
    simp only [virtualDegree, LinearMap.coe_comp, Function.comp_apply, map_sub, map_zsmul,
      virtualCharacter_ofClass, character_classOfRepresentation, character_classOf,
      LinearMap.proj_apply, Representation.char_one,
      character_oneDimensional, MonoidHom.one_apply, Units.val_one, zsmul_eq_mul, mul_one]
    push_cast
    ring
  have hle : Submodule.span ℤ (degreeZeroBrauerGenerators G) ≤ integral.toIntSubmodule :=
    Submodule.span_le.mpr hGen
  have hspan : degreeZeroBrauerSpan G = degreeZeroVirtualReps G :=
    DegreeZeroBrauer.finiteDegreeZeroBrauer G
  obtain ⟨z, hz⟩ := hle (hspan ▸ hdeg)
  change (z : ℂ) = virtualArtin (R := R) _ at hz
  rw [map_sub, map_zsmul, virtualArtin_one, smul_zero, sub_zero,
    virtualArtin_ofClassOfRepresentation] at hz
  exact ⟨z, by exact_mod_cast hz.symm⟩

/-- **The Artin expression is a natural number** (Serre, *Local Fields*, VI §2, Theorem 1′). -/
theorem exists_nat_artinConductor_of_isDiscreteValuationRing {V : Type uV} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ a : ℕ, artinConductor R G ρ = a := by
  obtain ⟨z, hz⟩ := exists_int_artinConductor_of_isDiscreteValuationRing (R := R) ρ
  have hz0 : 0 ≤ z := by
    have h := artinConductor_nonneg R G ρ
    rw [hz] at h
    exact_mod_cast h
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hz0).symm

/-- **The Swan expression is a natural number**: it is the Artin expression minus the
codimension of the `G_0`-invariants, and it is non-negative. -/
theorem exists_nat_swanConductor_of_isDiscreteValuationRing {V : Type uV} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ s : ℕ, swanConductor R G ρ = s := by
  obtain ⟨a, ha⟩ := exists_nat_artinConductor_of_isDiscreteValuationRing (R := R) ρ
  have htame := artinConductor_eq_tame_add_swan R G ρ
  have hs := swanConductor_nonneg R G ρ
  have hle : fixedCodimension G ρ (lowerGroup R G 0) ≤ a := by
    have h : (fixedCodimension G ρ (lowerGroup R G 0) : ℚ) ≤ a := by
      rw [← ha, htame]
      linarith
    exact_mod_cast h
  refine ⟨a - fixedCodimension G ρ (lowerGroup R G 0), ?_⟩
  rw [Nat.cast_sub hle, ← ha, htame]
  ring

end Integrality

end Langlands.Ramification
