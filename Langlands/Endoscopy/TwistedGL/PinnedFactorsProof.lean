import Langlands.Endoscopy.TwistedGL.PinnedFactorsStatement
import Langlands.Endoscopy.GenericIntertwining.PinnedPairTransportProof
import Langlands.Representation.Classification.TemperedUnitarityGenericityProof
import Langlands.Representation.RankinSelberg.EqualRankSwapFactors
import Langlands.Representation.RankinSelberg.GenericModel
import Langlands.Representation.RankinSelberg.GenericLanglandsPairEpsilonFactorComparisonProof
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonFactorExistenceProof
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonUniverseComparisonProof

/-! # Pinned transport of the normalizing factors on twisted GL -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining RankinSelberg Whittaker
open GenericIntertwining _root_.Polynomial

universe u v w z

/-! ### Inversions of the twisted Weyl element -/

/-- `(i, j)` is an inversion of `w₀ σ w₀` exactly when `(j̄, ī)` is an inversion of `σ`,
where `ī` is the reversed index. -/
theorem mem_permutationInversions_thetaWeyl {r : ℕ} (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    (i, j) ∈ permutationInversions r (thetaWeyl σ) ↔
      (j.rev, i.rev) ∈ permutationInversions r σ := by
  simp only [permutationInversions, thetaWeyl, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- A product over the inversions of `w₀ σ w₀` is the product over the inversions of `σ`
after reversing both indices and exchanging them. -/
theorem prod_permutationInversions_thetaWeyl {M : Type*} [CommMonoid M] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (g : Fin r × Fin r → M) :
    ∏ ij ∈ permutationInversions r (thetaWeyl σ), g ij =
      ∏ ij ∈ permutationInversions r σ, g (ij.2.rev, ij.1.rev) := by
  refine Finset.prod_nbij' (fun ij => (ij.2.rev, ij.1.rev)) (fun ij => (ij.2.rev, ij.1.rev))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    exact (mem_permutationInversions_thetaWeyl σ i j).mp h
  · rintro ⟨i, j⟩ h
    apply (mem_permutationInversions_thetaWeyl σ _ _).mpr
    simpa only [Fin.rev_rev] using h
  · rintro ⟨i, j⟩ _
    simp only [Fin.rev_rev]
  · rintro ⟨i, j⟩ _
    simp only [Fin.rev_rev]
  · rintro ⟨i, j⟩ _
    simp only [Fin.rev_rev]

/-! ### Exchange of the two members of an epsilon certificate -/

/-- For representations of Whittaker type, the symmetric epsilon relation does not
depend on the order of the pair. -/
theorem isPadicSymmetricEpsilonFactor_comm {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (μ : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier)
    {r n : ℕ} {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
    (hπ : letI := F.canonicalTopologicalData.topology
      IsOfWhittakerType r (standardCharacter ψ r) π)
    (hτ : letI := F.canonicalTopologicalData.topology
      IsOfWhittakerType n (standardCharacter ψ n) τ)
    (e : ℂˣ × ℤ) :
    IsPadicSymmetricEpsilonFactor F ψ μ π τ e ↔ IsPadicSymmetricEpsilonFactor F ψ μ τ π e := by
  by_cases hnr : n < r
  · rw [isPadicSymmetricEpsilonFactor_of_le hnr.le, isPadicSymmetricEpsilonFactor_of_lt hnr]
  · by_cases hrn : r < n
    · rw [isPadicSymmetricEpsilonFactor_of_lt hrn, isPadicSymmetricEpsilonFactor_of_le hrn.le]
    · obtain rfl : n = r := by omega
      rw [isPadicSymmetricEpsilonFactor_of_le le_rfl, isPadicSymmetricEpsilonFactor_of_le le_rfl]
      exact isPadicPairEpsilonFactor_swap_equalRank F ψ μ π τ hπ hτ e

private theorem and_of_left_imp {A B : Prop} (ha : A) (hb : A → B) : A ∧ B := ⟨ha, hb ha⟩

/-! ### The theorem -/

/-- The epsilon monomial and the inversion data are transported by the pinned twist,
and the normalizing numerator and denominator are unchanged. -/
theorem pinnedFactors : PinnedFactorsStatement.{u,v,z} := by
  intro p hp F K hK hAlg c hc T
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hcont ψ ν hψ
  refine and_of_left_imp ?_ fun heps => ?_
  · intro n m hn hm π τ a hi ha ht hi' ha' ht' h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let θ (r : ℕ) := glTwistContinuous c r hc hcont
    let πθ := SmoothRep.pullback (θ (n + 1)) π
    let τθ := SmoothRep.pullback (θ (m + 1)) τ
    have hiπ : πθ.representation.IsIrreducible :=
      (isIrreducible_comp_continuousMulEquiv_iff π.representation (θ _)).mpr hi
    have htπ : T.IsTempered πθ.representation :=
      T.isTempered_comp_continuousMulEquiv _ (θ _) ht
    have hiτ : τθ.representation.IsIrreducible :=
      (isIrreducible_comp_continuousMulEquiv_iff τ.representation (θ _)).mpr hi'
    have htτ : T.IsTempered τθ.representation :=
      T.isTempered_comp_continuousMulEquiv _ (θ _) ht'
    have hiτd := (SmoothRep.isIrreducible_contragredient_iff
      (compactOpen_cofinal F T _) τ ht'.isAdmissible).mpr hi'
    have hiπd := (SmoothRep.isIrreducible_contragredient_iff
      (compactOpen_cofinal F T _) πθ htπ.isAdmissible).mpr hiπ
    have htτd := ht'.smoothContragredient
    have htπd := htπ.smoothContragredient
    have gπ := (Classification.temperedUnitarityAndGenericity.{u,v} F T n π hi ht).2 ψ
    have gτd := (Classification.temperedUnitarityAndGenericity.{u,v} F T m
      τ.contragredient hiτd htτd).2 ψ
    have gτθ := (Classification.temperedUnitarityAndGenericity.{u,v} F T m τθ hiτ htτ).2 ψ
    have gπd := (Classification.temperedUnitarityAndGenericity.{u,v} F T n
      πθ.contragredient hiπd htπd).2 ψ
    have hJ := genericLanglandsPairEpsilonFactorComparison.{u,v,v} p F ψ ν n m
      π τ.contragredient gπ gτd a h
    have hswap := (isPadicSymmetricEpsilonFactor_comm F ψ ν.val _ _
      (isOfWhittakerType_of_isGeneric F gπ) (isOfWhittakerType_of_isGeneric F gτd) a).mp hJ
    have hψ' : ∀ x, ψ (PinnedPair.padicAut F c hcont x) = ψ x := hψ
    have hcP := (FieldTransport.isPadicSymmetricEpsilonFactor_comp_iff
      (F := F) (E := F) (f := PinnedPair.padicAut F c hcont) (ψ := ψ) (ψ' := ψ) hψ'
      (PinnedPair.map_additiveHaar F c hc hcont ν.val).symm _ _ a).mp hswap
    let ea := ECR.SymmetricBlocks.pinnedDualEquiv c hc τ.representation hm ht'.isAdmissible hi'
    let eb := PinnedPair.dualPinnedEquiv c hc hcont π.representation hn ht.isAdmissible hi
    have hT := (IsPadicSymmetricEpsilonFactor.congr_equiv ea.symm eb).mp hcP
    obtain ⟨e₀, he₀⟩ := langlandsPairEpsilonFactorExistence.{u,v,v} p F ψ ν m n
      τθ πθ.contragredient hiτ htτ.isAdmissible hiπd htπd.isAdmissible
    have he₀' := langlandsPairEpsilonUniverseComparison.{u,v,v} p F ψ ν.val m n
      τθ πθ.contragredient e₀ he₀
    have hJ' := genericLanglandsPairEpsilonFactorComparison.{u,v,v} p F ψ ν m n
      τθ πθ.contragredient gτθ gπd e₀ he₀'
    have hea : e₀ = a := hJ'.unique hT
    subst hea
    exact he₀'
  · intro N B π σ L e hblk hfac
    refine ⟨fun ij hij => ?_, fun s => ⟨?_, ?_⟩⟩
    · obtain ⟨i, j⟩ := ij
      obtain ⟨hL, hε⟩ := hfac _ ((mem_permutationInversions_thetaWeyl σ i j).mp hij)
      obtain ⟨hi₁, ha₁, ht₁⟩ := hblk j.rev
      obtain ⟨hi₂, ha₂, ht₂⟩ := hblk i.rev
      exact ⟨pinnedPairTransport.{u,v,z} F c hc hcont ψ ν (B.positive _) (B.positive _)
          (π j.rev) (π i.rev) _ hi₁ ht₁ hi₂ ht₂ hL,
        heps (B.positive _) (B.positive _) (π j.rev) (π i.rev) _ hi₁ ha₁ ht₁ hi₂ ha₂ ht₂ hε⟩
    · unfold normalizingNumerator
      refine (prod_permutationInversions_thetaWeyl σ _).trans
        (Finset.prod_congr rfl fun ij _ => ?_)
      simp only [thetaPairs, thetaParameter, Fin.rev_rev]
      rw [show 1 + -s ij.2 - -s ij.1 = 1 + s ij.1 - s ij.2 by ring]
    · unfold normalizingDenominator
      refine (prod_permutationInversions_thetaWeyl σ _).trans
        (Finset.prod_congr rfl fun ij _ => ?_)
      simp only [thetaPairs, thetaParameter, Fin.rev_rev]
      rw [show -s ij.2 - -s ij.1 = s ij.1 - s ij.2 by ring]

end Langlands.Endoscopy.TwistedGL
