import Langlands.Representation.RealReductive.CayleyCharacterCount
import Langlands.Representation.RealReductive.SplitAverageTraceProof
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.InducedCartanCharacterProof

/-! # Comparing ordinary induced traces through the Levi characters -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (ρ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- A regular character of the coefficient on the norm-one subgroup of its
zero Levi, with a choice of Haar measure. -/
def IsInducingCharacter (Θ : P.zeroLevi.zeroGroup → ℂ) : Prop :=
  ∃ μ : Measure P.zeroLevi.zeroGroup, μ.IsHaarMeasure ∧
    IsRegularCharacterFunction (R := P.zeroLevi) ρ 1 μ Θ

theorem exists_isInducingCharacter (hI : R.IsInnerType) (hd : P.IsBasicData ρ ν) :
    ∃ Θ, P.IsInducingCharacter ρ Θ := by
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R P hI).2.2.1
  let := P.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure P.zeroLevi.zeroGroup := Measure.haar
  have hχ : HasSplitCharacter P.zeroLevi ρ (1 : P.zeroLevi.splitComponent →* ℂˣ)⁻¹ := by
    intro a x
    rw [P.zeroLevi.splitComponent_coe_eq_one P.zeroLevi_zeroGroup_eq_top hM a,map_one]
    simp
  obtain ⟨Θ,hΘ⟩ := exists_regularCharacter_of_isUnitaryOnZeroGroup harishChandraRegularCharacter
    hM hd.isIrreducible (fun g => hd.isUnitary g.val) continuous_const hχ μ
  exact ⟨Θ,μ,inferInstance,hΘ⟩

private def splitToLevi : R.splitComponent →* P.leviSubgroup where
  toFun a := ⟨a,by
    obtain ⟨X,hX,h⟩ := R.mem_splitComponent.mp a.property
    rw [← h]
    exact (P.splitPartExp (P.centralSplitInclusion ⟨X,hX⟩)).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The covariance character of the tests for normalized induction. It is
the inverse of the character by which the split center acts. -/
def inductionTestCharacter : R.splitComponent →* ℂˣ where
  toFun a := Units.mk0 (Complex.exp (-ν (P.splitCoord (P.splitToLevi a)))) (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    simp [P.splitCoord_one]
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, map_mul, P.splitCoord_mul, map_add, neg_add,
      Complex.exp_add]

theorem continuous_inductionTestCharacter : Continuous (P.inductionTestCharacter ν) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have hf : Continuous P.splitToLevi := continuous_subtype_val.subtype_mk _
  have hc : Continuous fun a => (P.inductionTestCharacter ν a : ℂ) :=
    Complex.continuous_exp.comp (((show P.splitPart →ₗ[ℝ] ℂ from ν).continuous_of_finiteDimensional.comp
      (P.continuous_splitCoord.comp hf)).neg)
  apply Units.continuous_iff.mpr
  refine ⟨hc,?_⟩
  simpa only [Function.comp_def, map_inv, Units.val_inv_eq_inv_val] using
    hc.comp (continuous_inv (G := R.splitComponent))

theorem hasSplitCharacter_of_centralExponent (hI : R.IsInnerType) (Q : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
    (he : ∀ X, η (Q.centralSplitInclusion X) = ν (P.centralSplitInclusion X)) :
    HasSplitCharacter R (Q.normalizedInduction σ η) (P.inductionTestCharacter ν)⁻¹ := by
  rintro ⟨_,X,hX,rfl⟩ x
  let Z : R.lieSplitComponent := ⟨X,hX⟩
  refine (Q.normalizedInductionRep_exp_lieSplitComponent σ η hI Z x).trans ?_
  rw [he,MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
  change _ = (Complex.exp (-ν (P.splitCoord (P.splitPartExp (P.centralSplitInclusion Z)))))⁻¹ • x
  rw [P.splitCoord_splitPartExp,Complex.exp_neg,inv_inv]

section Trace
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (μA : Measure R.splitComponent) [μA.IsHaarMeasure]

set_option maxHeartbeats 1200000 in
/-- The ordinary character for the product Haar measure integrates the induced
class function against the split average of the global test. -/
theorem character_eq_inducedCharacter_integral (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData ρ ν) {Θ : P.zeroLevi.zeroGroup → ℂ} (hΘ : P.IsInducingCharacter ρ Θ)
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ)
    (hc : HasSplitCharacter R (P.normalizedInduction ρ ν) χ⁻¹) (f : GlobalTestFunction R) :
    Integrable (fun g : R.zeroGroup => splitAverage χ μA f (g : G) * P.inducedCharacter Θ ν g) μ ∧
    character (P.normalizedInduction ρ ν) (splitProductMeasure μ μA) f =
      ∫ g : R.zeroGroup, splitAverage χ μA f (g : G) * P.inducedCharacter Θ ν g ∂μ := by
  have hI := connectedRealPointsInnerType _ _ R hR
  obtain ⟨hhaar,havg,_⟩ := splitAverageTrace.{u,v,max v w} A G R hI μ μA
  obtain ⟨ht,_,htrace⟩ := havg χ hχ
  obtain ⟨μM,hμM,hM⟩ := hΘ
  obtain ⟨hi,he⟩ := inducedCharacterDistribution R hR P ρ ν hd μM hμM 1 Θ hM χ hc μ
    inferInstance _ (ht f)
  have hπ := P.hasGlobalCharacter_normalizedInduction ρ ν hI hd.isIrreducible hd.isUnitary
    (splitProductMeasure μ μA)
  exact ⟨hi,hasTraceUnique A G R (P.normalizedInduction ρ ν) R.zeroGroup μ _ _ _
    ((htrace _ hc f _).mp (hπ.2.1 f)) he⟩

variable {ι : Type i} [Fintype ι] (Q : ι → ParabolicPair R)
  (σ : (a : ι) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup)
  (η : (a : ι) → (Q a).ComplexDual)

set_option maxHeartbeats 1200000 in
/-- A sum identity of induced densities on the norm-one subgroup gives the
ordinary character identity when all exponents have the same central restriction. -/
theorem hasGlobalCharacterSum_of_inducedCharacter_ae (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData ρ ν) (hσ : ∀ a, (Q a).IsBasicData (σ a) (η a))
    (hc : ∀ a X, η a ((Q a).centralSplitInclusion X) = ν (P.centralSplitInclusion X))
    {Θ : P.zeroLevi.zeroGroup → ℂ} (hΘ : P.IsInducingCharacter ρ Θ)
    {Φ : (a : ι) → (Q a).zeroLevi.zeroGroup → ℂ}
    (hΦ : ∀ a, (Q a).IsInducingCharacter (σ a) (Φ a))
    (he : ∀ᵐ g ∂μ, P.inducedCharacter Θ ν g = ∑ a, (Q a).inducedCharacter (Φ a) (η a) g) :
    HasGlobalCharacterSum R (splitProductMeasure μ μA) (P.normalizedInduction ρ ν)
      (fun a => (Q a).normalizedInduction (σ a) (η a)) := by
  intro f
  have hI := connectedRealPointsInnerType _ _ R hR
  let χ := P.inductionTestCharacter ν
  have hχ := P.continuous_inductionTestCharacter ν
  have hs := P.character_eq_inducedCharacter_integral ρ ν μ μA hR hd hΘ χ hχ
    (P.hasSplitCharacter_of_centralExponent ν hI P ρ ν (fun _ => rfl)) f
  have ht (a : ι) := (Q a).character_eq_inducedCharacter_integral (σ a) (η a) μ μA hR
    (hσ a) (hΦ a) χ hχ (P.hasSplitCharacter_of_centralExponent ν hI _ _ _ (hc a)) f
  rw [hs.2]
  calc
    _ = ∫ g : R.zeroGroup, ∑ a, splitAverage χ μA f (g : G) *
        (Q a).inducedCharacter (Φ a) (η a) g ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with g hg
      rw [hg,Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => (ht a).1)]
      exact Finset.sum_congr rfl fun a _ => (ht a).2.symm
end Trace

section Count
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  {n : ℕ} (Q : Fin n → ParabolicPair R)
  (σ : (a : Fin n) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup)
  (η : (a : Fin n) → (Q a).ComplexDual)

/-- An expansion in induced densities with the same central exponent.
Equality off a Haar null set on the norm-one subgroup suffices. -/
def HasInducedCharacterSum : Prop :=
  (∀ a X, η a ((Q a).centralSplitInclusion X) = ν (P.centralSplitInclusion X)) ∧
  ∃ (Θ : P.zeroLevi.zeroGroup → ℂ) (Φ : (a : Fin n) → (Q a).zeroLevi.zeroGroup → ℂ),
    P.IsInducingCharacter ρ Θ ∧ (∀ a, (Q a).IsInducingCharacter (σ a) (Φ a)) ∧
    ∀ᵐ g ∂μ, P.inducedCharacter Θ ν g = ∑ a, (Q a).inducedCharacter (Φ a) (η a) g

set_option maxHeartbeats 1200000 in
/-- Comparing induced densities and bounding the commutant proves irreducibility
of all the proposed inductions and identifies the sum, including its length. -/
theorem hasFineInductionSum_of_inducedCharacter_count (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData ρ ν) (hν : ∀ X, (ν X).re = 0)
    (hf : ∀ a, (Q a).IsFineBasicData (σ a) (η a) ∧ ∀ X, (η a X).re = 0)
    (he : P.HasInducedCharacterSum ρ ν μ Q σ η)
    (hcount : Module.finrank ℂ (P.normalizedInduction ρ ν).commutant ≤ n) :
    Module.finrank ℂ (P.normalizedInduction ρ ν).commutant = n ∧ P.HasFineInductionSum ρ ν n := by
  have hI := connectedRealPointsInnerType _ _ R hR
  let := R.locallyCompactSpace
  let := R.locallyCompactSpace_zeroGroup
  obtain ⟨e, _⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
  let : LocallyCompactSpace (R.zeroGroup × R.splitComponent) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace R.splitComponent :=
    (isOpenQuotientMap_snd (X := R.zeroGroup)).locallyCompactSpace
  let μA : Measure R.splitComponent := Measure.haar
  have hm := (splitAverageTrace.{u,v,max v w} A G R hI μ μA).1
  obtain ⟨hc,Θ,Φ,hΘ,hΦ,hae⟩ := he
  have hg := P.hasGlobalCharacterSum_of_inducedCharacter_ae ρ ν μ μA Q σ η hR hd
    (fun a => (hf a).1.1) hc hΘ hΦ hae
  have hsum := P.normalizedInduction_isOrthogonalSumOf_of_globalCharacter_count ρ ν Q σ η
    hI hd.isIrreducible hd.isUnitary hν
    (fun a => ⟨(hf a).1.1.isIrreducible, (hf a).1.1.isUnitary⟩) (fun a => (hf a).2) hg hcount
  have ht : P.HasFineInductionSum ρ ν n :=
    ⟨Q,σ,η,P.isUnitary_normalizedInduction ρ ν hI hd.isUnitary hν,hsum,hf⟩
  exact ⟨le_antisymm hcount (HasFineInductionSum.le_finrank_commutant P ρ ν ht),ht⟩

theorem hasCayleyDecomposition_of_inducedCharacter_count (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData ρ ν) (hν : ∀ X, (ν X).re = 0)
    (hf : ∀ a, (Q a).IsFineBasicData (σ a) (η a) ∧ ∀ X, (η a X).re = 0)
    (he : P.HasInducedCharacterSum ρ ν μ Q σ η)
    (hcount : Module.finrank ℂ (P.normalizedInduction ρ ν).commutant ≤ n) :
    P.HasCayleyDecomposition ρ ν :=
  (P.hasCayleyDecomposition_iff_exists_fineInductionSum ρ ν hR).mpr
    ⟨n,(P.hasFineInductionSum_of_inducedCharacter_count ρ ν μ Q σ η hR hd hν hf he hcount).2⟩
end Count

end Langlands.RealReductive.ParabolicPair
