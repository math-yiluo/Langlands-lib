import Langlands.Endoscopy.Rigid.Global.DecompositionSection
import Langlands.AlgebraicGeometry.FiniteEtale.UniformizerBinomialPullback
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Choices of finite levels for local vanishing

Arithmetic choices of finite Galois levels used in the proof of local vanishing
for the global rigid band (Kaletha, *Global rigid inner forms*, Proposition 3.4.5).

* Fibres of the transition maps between finite quotients all have the same
  cardinality, which multiplies the order of the smaller quotient to the order of
  the larger one; sums of pulled back functions are multiplied by it.
* Since the decomposition map at a place is a closed embedding, every open
  neighbourhood of `1` in the local Galois group contains the preimage of an open normal
  subgroup of the global Galois group.
* The local Galois group of a fraction field of a discrete valuation ring of
  characteristic zero has open subgroups of every positive index, namely the
  fixers of `K(α)` for a root `α` of `X ^ m - π`, which is Eisenstein.
* Hence at finitely many finite places the local degrees of a finite level can be
  made divisible by any given positive integer, while at infinite places the
  local finite quotients have order dividing `2`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois Polynomial

universe u

section Fibre

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Summing a function pulled back along a transition map multiplies the sum by
the common cardinality of the fibres. -/
theorem sum_quotMap_eq_card_fibre_smul {a b : Level K L} (h : a ≤ b) {A : Type*}
    [AddCommMonoid A] (g : a.Quot → A) :
    ∑ y, g (quotMap h y) = (fibre h 1).card • ∑ x, g x := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (quotMap h), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← card_fibre h x 1, ← Finset.sum_const]
  refine Finset.sum_congr ?_ fun y hy => ?_
  · ext y
    simp [mem_fibre]
  · exact congrArg g (Finset.mem_filter.mp hy).2

/-- The common cardinality of the fibres times the order of the smaller finite
quotient is the order of the larger one. -/
theorem card_fibre_mul_card {a b : Level K L} (h : a ≤ b) :
    (fibre h 1).card * Nat.card a.Quot = Nat.card b.Quot := by
  classical
  have := sum_quotMap_eq_card_fibre_smul h (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← this]

end Fibre

section ClosedEmbedding

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- Every open neighbourhood of `1` in a local Galois group contains the preimage,
under the decomposition map, of an open normal subgroup of the global Galois group
inside any prescribed one. -/
theorem exists_openNormalSubgroup_comap_le (v : Place F)
    (W : Set Gal(AlgebraicClosure (Completion v)/Completion v)) (hW : IsOpen W) (h1W : 1 ∈ W)
    (L₀ : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) :
    ∃ L : OpenNormalSubgroup Gal(AlgebraicClosure F/F), L ≤ L₀ ∧
      ∀ σ, decomp ι v σ ∈ L → σ ∈ W := by
  have hemb : Topology.IsClosedEmbedding (decomp ι v) :=
    (map_continuous (decomp ι v)).isClosedEmbedding (decomp_injective ι v)
  obtain ⟨U, hU, hUW⟩ := hemb.isInducing.isOpen_iff.mp hW
  have h1 : (1 : Gal(AlgebraicClosure F/F)) ∈ U := by
    have : (1 : Gal(AlgebraicClosure (Completion v)/Completion v)) ∈ decomp ι v ⁻¹' U := by
      rw [hUW]
      exact h1W
    simpa using this
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  refine ⟨H ⊓ L₀, inf_le_right, fun σ hσ => ?_⟩
  have : σ ∈ decomp ι v ⁻¹' U := hH (inf_le_left (a := H) (b := L₀) hσ)
  rw [hUW] at this
  exact this

end ClosedEmbedding

section OpenSubgroups

/-- The absolute Galois group of the fraction field of a discrete valuation ring
of characteristic zero has an open subgroup of every positive index: the fixer of
`K(α)` for a root `α` of the Eisenstein polynomial `X ^ m - π`. -/
theorem exists_openSubgroup_index_eq (K : Type u) [Field K] [CharZero K]
    (W : Type*) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Algebra W K]
    [IsFractionRing W K] {m : ℕ} (hm : m ≠ 0) :
    ∃ U : OpenSubgroup Gal(AlgebraicClosure K/K),
      (U : Subgroup Gal(AlgebraicClosure K/K)).index = m := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hirr := AlgebraicGeometry.FiniteEtale.irreducible_uniformizerBinomial W K hπ hm
  set p : K[X] := X ^ m - C (algebraMap W K π) with hp
  have hmonic : p.Monic := monic_X_pow_sub_C _ hm
  have hdeg : p.natDegree = m := natDegree_X_pow_sub_C
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) p
    (by rw [degree_eq_natDegree hmonic.ne_zero, hdeg]; exact_mod_cast hm)
  have hint : IsIntegral K α := ⟨p, hmonic, hα⟩
  have hmin : minpoly K α = p := (minpoly.eq_of_irreducible_of_monic hirr hα hmonic).symm
  let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {α}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hint
  refine ⟨⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, ?_⟩
  change E.fixingSubgroup.index = m
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.adjoin.finrank hint,
    hmin, hdeg]

variable {F : Type u} [Field F] [NumberField F]

/-- The local Galois group at a finite place has open subgroups of every positive
index. -/
theorem exists_openSubgroup_index_eq_finite (v : HeightOneSpectrum (𝓞 F)) {m : ℕ}
    (hm : m ≠ 0) :
    ∃ U : OpenSubgroup Gal(AlgebraicClosure (Completion (.inr v : Place F))/
        Completion (.inr v : Place F)),
      (U : Subgroup Gal(AlgebraicClosure (Completion (.inr v : Place F))/
        Completion (.inr v : Place F))).index = m := by
  have : CharZero (v.adicCompletion F) := inferInstanceAs (CharZero (Completion (.inr v : Place F)))
  have : IsFractionRing (v.adicCompletionIntegers F) (v.adicCompletion F) :=
    (HeightOneSpectrum.adicCompletionIntegers.integers F v).isFractionRing
  exact exists_openSubgroup_index_eq (v.adicCompletion F) (v.adicCompletionIntegers F) hm

end OpenSubgroups

section Places

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- At a finite place, the local degree of the transition to a sufficiently small
finite level is divisible by any given positive integer. -/
theorem exists_dvd_card_fibre (i : Index F) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (hn : n ≠ 0) (L₀ : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) :
    ∃ L : OpenNormalSubgroup Gal(AlgebraicClosure F/F), L ≤ L₀ ∧
      ∀ (j : Index F) (h : i ≤ j),
        (j.level.subgroup : Subgroup Gal(AlgebraicClosure F/F)) ≤ L →
          n ∣ (fibre (Index.atPlace_le ι h (.inr v)) 1).card := by
  set D := ((i.atPlace ι (.inr v)).subgroup : Subgroup
    Gal(AlgebraicClosure (Completion (.inr v : Place F))/Completion (.inr v : Place F)))
  have hD : D.index ≠ 0 := by
    rw [Subgroup.index]
    exact Nat.card_pos.ne'
  obtain ⟨U, hU⟩ := exists_openSubgroup_index_eq_finite v (mul_ne_zero hn hD)
  obtain ⟨L, hL0, hL⟩ := exists_openNormalSubgroup_comap_le ι (.inr v) U U.isOpen U.one_mem L₀
  refine ⟨L, hL0, fun j h hj => ?_⟩
  have key := card_fibre_mul_card (Index.atPlace_le ι h (.inr v))
  have hle : ((j.atPlace ι (.inr v)).subgroup : Subgroup
      Gal(AlgebraicClosure (Completion (.inr v : Place F))/Completion (.inr v : Place F))) ≤ U :=
    fun σ hσ => hL σ (hj hσ)
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [hU] at hdvd
  change n * Nat.card (i.atPlace ι (.inr v)).Quot ∣ Nat.card (j.atPlace ι (.inr v)).Quot at hdvd
  rw [← key] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos hdvd

/-- At the finite places of a finite set, the local degrees of the transition to a
sufficiently small finite level are divisible by any given positive integer. -/
theorem exists_dvd_card_fibre_finset (i : Index F) (T : Finset (Place F)) {n : ℕ}
    (hn : n ≠ 0) (L₀ : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) :
    ∃ L : OpenNormalSubgroup Gal(AlgebraicClosure F/F), L ≤ L₀ ∧
      ∀ (j : Index F) (h : i ≤ j),
        (j.level.subgroup : Subgroup Gal(AlgebraicClosure F/F)) ≤ L →
          ∀ v : HeightOneSpectrum (𝓞 F), (.inr v : Place F) ∈ T →
            n ∣ (fibre (Index.atPlace_le ι h (.inr v)) 1).card := by
  classical
  induction T using Finset.induction_on generalizing L₀ with
  | empty => exact ⟨L₀, le_rfl, fun _ _ _ v hv => absurd hv (Finset.notMem_empty _)⟩
  | insert w T _ ih =>
    rcases w with w | w
    · obtain ⟨L, hL, hLT⟩ := ih L₀
      refine ⟨L, hL, fun j h hj v hv => hLT j h hj v ?_⟩
      simpa using hv
    · obtain ⟨L₁, h₁, hL₁⟩ := exists_dvd_card_fibre ι i w hn L₀
      obtain ⟨L, hL, hLT⟩ := ih L₁
      refine ⟨L, hL.trans h₁, fun j h hj v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with hv | hv
      · cases hv
        exact hL₁ j h (hj.trans hL)
      · exact hLT j h hj v hv

/-- The local Galois group at an infinite place has at most two elements. -/
theorem card_galois_infinite_le_two (w : InfinitePlace F) :
    Nat.card Gal(AlgebraicClosure (Completion (.inl w : Place F))/
      Completion (.inl w : Place F)) ≤ 2 := by
  classical
  change Nat.card Gal(AlgebraicClosure w.Completion/w.Completion) ≤ 2
  by_cases hw : w.IsReal
  · let f : Bool → Gal(AlgebraicClosure w.Completion/w.Completion) :=
      fun b => if b then GaloisCohomology.closureConj w hw else 1
    have hf : Function.Surjective f := fun σ => by
      rcases GaloisCohomology.eq_one_or_eq_closureConj w hw σ with h | h
      · exact ⟨false, by simp [f, h]⟩
      · exact ⟨true, by simp [f, h]⟩
    simpa using Nat.card_le_card_of_surjective f hf
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let f : Unit → Gal(AlgebraicClosure w.Completion/w.Completion) := fun _ => 1
    have hf : Function.Surjective f := fun σ =>
      ⟨(), (GaloisCohomology.eq_one_of_isComplex w hc σ).symm⟩
    have := Nat.card_le_card_of_surjective f hf
    simp only [Nat.card_unique] at this
    omega

/-- At an infinite place, the local finite quotients have order dividing `2`. -/
theorem card_atPlace_quot_dvd_two (i : Index F) (w : InfinitePlace F) :
    Nat.card (i.atPlace ι (.inl w)).Quot ∣ 2 := by
  have : Finite Gal(AlgebraicClosure (Completion (.inl w : Place F))/
      Completion (.inl w : Place F)) := GaloisCohomology.finite_closureGalois w
  have h1 : Nat.card (i.atPlace ι (.inl w)).Quot ≤ 2 :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)).trans
      (card_galois_infinite_le_two w)
  have h2 : 0 < Nat.card (i.atPlace ι (.inl w)).Quot := Nat.card_pos
  interval_cases h : Nat.card (i.atPlace ι (.inl w)).Quot <;> simp

end Places

end Langlands.Endoscopy.Rigid.Global
