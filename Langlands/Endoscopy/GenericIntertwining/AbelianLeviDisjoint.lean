import Langlands.Endoscopy.GenericIntertwining.AbelianLeviCartan
import Langlands.Representation.RealReductive.InducedCharacterFiniteDimensionalDistribution
import Langlands.Representation.RealReductive.TraceSubquotient
import Langlands.Representation.RealReductive.NormalizedInductionNontrivialProof

/-! # Conjugacy of inducing characters for an abelian Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (hR : R.IsConnectedRealPoints) (hc : ∀ x y : P.leviSubgroup, x * y = y * x)
  (δ δ' : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν ν' : P.ComplexDual)

local notation "L" => P.leviSubgroup
local notation "T" => P.leviCartanAlgebra
local notation "H" => R.cartanSubgroup T
local notation "N" => Subgroup.normalizer (H : Set R.zeroGroup)

private def inducingTrace (m : P.zeroLevi.zeroGroup) : ℂ :=
  operatorTrace (δ.action (m : P.zeroLeviSubgroup))

include hc in
private theorem term_conj (x y : L) :
    P.inducingCharacterTerm (P.inducingTrace δ) ν (y * x * y⁻¹) =
      P.inducingCharacterTerm (P.inducingTrace δ) ν x := by
  rw [hc y x, mul_inv_cancel_right]

private theorem inducingTrace_term (l : L) :
    P.inducingCharacterTerm (P.inducingTrace δ) ν l =
    (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) *
      (Complex.exp (ν (P.splitCoord l)) * operatorTrace (δ.action (P.zeroLeviPart l))) := by
  classical
  have hmem : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup :=
    P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _
  change (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) *
    (if hm : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup then
      P.inducingTrace δ ⟨P.zeroLeviPart l, hm⟩ else 0) * Complex.exp (ν (P.splitCoord l)) = _
  rw [dite_eq_left hmem, mul_assoc, mul_comm (P.inducingTrace δ _)]
  rfl

section Trace

variable [FiniteDimensional ℂ δ.Space] [FiniteDimensional ℂ δ'.Space]

set_option maxHeartbeats 600000 in
include hR hc in
private theorem trace_induction_abelianLevi (hδ : δ.IsUnitary)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (f : TestFunction R 1) :
    Integrable (fun g : R.zeroGroup => f.val (g : G) *
      P.inducedCharacter (P.inducingTrace δ) ν g) μ ∧
    HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
      (∫ g : R.zeroGroup, f.val (g : G) * P.inducedCharacter (P.inducingTrace δ) ν g ∂μ) := by
  let a := P.finiteDimensionalInducingClassFunction δ ν
  let ha := P.finiteDimensionalInducingClassFunction_conj δ ν
  let w : R.zeroGroup → ℂ := fun g => f.val (g : G)
  let F := P.leviConjugationFiberSum a ha w
  have heq : F =ᵐ[μ] fun g => w g * P.inducedCharacter (P.inducingTrace δ) ν g :=
    (R.ae_isStronglyRegular_zeroGroup hR μ).mono fun _ hg =>
      P.leviConjugationFiberSum_eq_inducedCharacter hR hg _ ν (P.term_conj hc δ ν) a ha
        (fun z _ => P.inducingTrace_term δ ν ⟨(z : R.zeroGroup),z.property⟩) w
  let := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  let : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  obtain ⟨hi, ht⟩ := P.hasTraceOn_leviConjugationFiberSum δ ν hR hδ μ haar haar f
  exact ⟨hi.congr heq, integral_congr_ae heq ▸ ht⟩

include hR hc in
private theorem ae_inducedCharacter_eq_of_equiv (hδ : δ.IsUnitary) (hδ' : δ'.IsUnitary)
    (he : (P.normalizedInduction δ ν).IsEquivalent (P.normalizedInduction δ' ν'))
    (μH : Measure H) [μH.IsHaarMeasure] :
    ∀ᵐ h : H ∂μH, R.IsRegular (h : G) →
      P.inducedCharacter (P.inducingTrace δ) ν h = P.inducedCharacter (P.inducingTrace δ') ν' h := by
  let := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := haar
  let F := P.inducedCharacter (P.inducingTrace δ) ν
  let F' := P.inducedCharacter (P.inducingTrace δ') ν'
  have heq : F =ᵐ[μ] F' := by
    obtain ⟨e,he⟩ := he
    refine ae_eq_of_hasTraceOn (connectedRealPointsInnerType A G R hR)
      (P.normalizedInduction δ' ν') 1 continuous_const μ ?_ ?_
    · intro f hf
      obtain ⟨hi,ht⟩ := P.trace_induction_abelianLevi hR hc δ ν hδ μ ⟨f,hf⟩
      exact ⟨hi, hasTraceOn_of_continuousLinearEquiv _ _ _ _ _ _ e (fun g x => (he g x).symm) ht⟩
    · exact fun f hf => P.trace_induction_abelianLevi hR hc δ' ν' hδ' μ ⟨f,hf⟩
  have ha : (fun _ => (0 : ℂ)) =ᵐ[μ] fun x => F x - F' x :=
    heq.mono fun _ hx => (sub_eq_zero.mpr hx).symm
  have hi (g y : R.zeroGroup) : F (y * g * y⁻¹) - F' (y * g * y⁻¹) = F g - F' g := by
    unfold F F'
    rw [P.inducedCharacter_conj _ _ hR (P.term_conj hc δ ν),
      P.inducedCharacter_conj _ _ hR (P.term_conj hc δ' ν')]
  exact (ae_cartanSubgroup_of_ae_eq hR (P.thetaStable_abelianLevi hc) μ μH
    continuousOn_const hi ha).mono fun h hh hr => sub_eq_zero.mp (hh hr).symm

end Trace

private def cartanToLevi (n : N) : H →* L where
  toFun := P.cartanLeviConjugate (P.split_abelianLevi hc) n
  map_one' := by
    apply Subtype.ext
    rw [P.coe_cartanLeviConjugate]
    simp
  map_mul' x y := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, P.coe_cartanLeviConjugate]
    group

private theorem continuous_cartanToLevi (n : N) : Continuous (P.cartanToLevi hc n) := by
  apply Continuous.subtype_mk
  change Continuous (fun h : H => (P.cartanLeviConjugate (P.split_abelianLevi hc) n h : G))
  simp only [P.coe_cartanLeviConjugate]
  fun_prop

variable (χ χ' : P.leviSubgroup →* ℂ)
  (hχ : ∀ x, Complex.exp (ν (P.splitCoord x)) * operatorTrace (δ.action (P.zeroLeviPart x)) = χ x)
  (hχ' : ∀ x, Complex.exp (ν' (P.splitCoord x)) * operatorTrace (δ'.action (P.zeroLeviPart x)) = χ' x)

include hc hχ in
private theorem character_term_eq (x : L) :
    P.inducingCharacterTerm (P.inducingTrace δ) ν x =
      (Real.sqrt |P.leviGroup.weylDiscriminant 1| : ℂ) * χ x := by
  rw [P.inducingTrace_term, hχ, P.discriminant_abelianLevi hc]

include hR hc in
private theorem levi_disc_ne_zero (h : H) (hr : R.IsRegular (h : G)) :
    (Real.sqrt |P.leviGroup.weylDiscriminant 1| : ℂ) ≠ 0 := by
  let x : L := ⟨h, RealReductiveGroup.cartanSubgroup_mem_leviSubgroup (P.split_abelianLevi hc) h⟩
  have hd := P.abs_weylDiscriminant_levi hR x
  rw [P.discriminant_abelianLevi hc] at hd
  refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ?_)
  exact lt_of_le_of_ne (abs_nonneg _) fun hz => (abs_pos.mpr hr).ne' (hd.trans (by rw [← hz, mul_zero]))

variable [FiniteDimensional ℂ δ.Space] [FiniteDimensional ℂ δ'.Space]
  (hδ : δ.IsUnitary) (hδ' : δ'.IsUnitary)
  (he : (P.normalizedInduction δ ν).IsEquivalent (P.normalizedInduction δ' ν'))
  (hcχ : Continuous χ) (hcχ' : Continuous χ')

set_option maxHeartbeats 600000 in
include hR hc hδ hδ' hχ hχ' he hcχ hcχ' in
private theorem match_cartan_characters :
    ∃ i j : N, χ.comp (P.cartanToLevi hc i) = χ'.comp (P.cartanToLevi hc j) := by
  classical
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup T).locallyCompactSpace
  let μH : Measure H := haar
  have ht := P.thetaStable_abelianLevi hc
  obtain ⟨s,hs,hrep⟩ := P.exists_ae_isLeviClassRepresentatives_cartanLeviConjugate
    (P.split_abelianLevi hc) hR ht μH
  have hchar := P.ae_inducedCharacter_eq_of_equiv hR hc δ δ' ν ν' hδ hδ' he μH
  apply exists_matching_character s hs
  let F (c : L →* ℂ) := fun h : H => ∑ i ∈ s, c (P.cartanToLevi hc i h)
  have hcont (c : L →* ℂ) (hcc : Continuous c) : Continuous (F c) :=
    continuous_finsetSum _ fun i _ => hcc.comp (P.continuous_cartanToLevi hc i)
  suffices hae : F χ =ᵐ[μH] F χ' from congrFun (Measure.eq_of_ae_eq hae (hcont _ hcχ) (hcont _ hcχ'))
  filter_upwards [hchar,hrep,R.ae_isRegular_cartanSubgroup hR ht.1 μH] with h hh hrep hr
  obtain ⟨hs',hj⟩ := hrep hr
  have hd : (Real.sqrt |R.weylDiscriminant (h : G)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hr))
  specialize hh hr
  rw [P.inducedCharacter_eq _ _ (P.term_conj hc δ ν) hr hs',
    P.inducedCharacter_eq _ _ (P.term_conj hc δ' ν') hr hs',
    Finset.sum_image hj, Finset.sum_image hj] at hh
  simp only [P.character_term_eq hc δ ν χ hχ, P.character_term_eq hc δ' ν' χ' hχ',
    ← Finset.mul_sum] at hh
  exact mul_left_cancel₀ (P.levi_disc_ne_zero hR hc h hr) (mul_left_cancel₀ (inv_ne_zero hd) hh)

omit [FiniteDimensional ℂ δ.Space] [FiniteDimensional ℂ δ'.Space] in
include hR he in
private theorem match_central_exponent [Nontrivial δ.Space] (X : R.lieSplitComponent) :
    Complex.exp (ν (P.centralSplitInclusion X)) = Complex.exp (ν' (P.centralSplitInclusion X)) := by
  have hi := connectedRealPointsInnerType A G R hR
  have : Nontrivial (P.normalizedInductionSpace δ ν) :=
    normalizedInductionNontrivial R hR P δ ν inferInstance
  obtain ⟨x,hx⟩ := exists_ne (0 : P.normalizedInductionSpace δ ν)
  obtain ⟨e,he⟩ := he
  have hh := he (R.exp X.val) x
  change P.normalizedInductionSpace δ ν ≃L[ℂ] P.normalizedInductionSpace δ' ν' at e
  change e (P.normalizedInductionRep δ ν (R.exp X.val) x) =
    P.normalizedInductionRep δ' ν' (R.exp X.val) (e x) at hh
  rw [P.normalizedInductionRep_exp_lieSplitComponent δ ν hi X,
    P.normalizedInductionRep_exp_lieSplitComponent δ' ν' hi X, map_smul] at hh
  exact smul_left_injective ℂ (show e x ≠ 0 from (map_ne_zero_iff e e.injective).mpr hx) hh

omit [FiniteDimensional ℂ δ.Space] in
include hχ in
private theorem character_splitPartExp (X : P.splitPart) :
    χ (P.splitPartExp X) = Complex.exp (ν X) := by
  have ht := hχ 1
  have h1 : P.zeroLeviPart 1 = 1 := P.zeroLeviPart_of_mem 1
  rw [P.splitCoord_one, map_zero, Complex.exp_zero, one_mul, h1, map_one χ] at ht
  have hz : P.zeroLeviPart (P.splitPartExp X) = 1 := by
    apply Subtype.ext
    simpa only [one_mul, Subgroup.coe_one] using
      P.zeroLeviPart_mul_splitPartExp_of_mem (m := 1) P.zeroLeviSubgroup.one_mem X
  rw [← hχ, P.splitCoord_splitPartExp, hz, ht, mul_one]

include hR hc hδ hδ' hχ hχ' he hcχ hcχ' in
private theorem conjugate_on_cartan :
    ∃ g : G, ∀ x : L, (x : G) ∈ R.zeroGroup → ∃ y : L,
      (y : G) = g * (x : G) * g⁻¹ ∧ χ y = χ' x := by
  obtain ⟨i,j,heq⟩ := P.match_cartan_characters hR hc δ δ' ν ν' χ χ' hχ hχ' hδ hδ' he hcχ hcχ'
  refine ⟨(i : G) * (j : G)⁻¹, fun x hx => ?_⟩
  let t : H := ⟨⟨x,hx⟩, P.mem_cartanSubgroup_abelianLevi hc _ x.property⟩
  let h := R.cartanConj T j t
  have hh : (h : G) = (j : G)⁻¹ * (x : G) * (j : G) := rfl
  have hh' : P.cartanToLevi hc j h = x := by
    apply Subtype.ext
    change (P.cartanLeviConjugate (P.split_abelianLevi hc) j h : G) = _
    rw [P.coe_cartanLeviConjugate, hh]
    group
  refine ⟨P.cartanToLevi hc i h, ?_, ?_⟩
  · change (P.cartanLeviConjugate (P.split_abelianLevi hc) i h : G) = _
    rw [P.coe_cartanLeviConjugate, hh]
    group
  · exact (DFunLike.congr_fun heq h).trans (congrArg χ' hh')

include hR hc hδ hδ' hχ hχ' he hcχ hcχ' in
/-- Equivalent normalized inductions of unitary finite dimensional data with character
traces on an abelian Levi have conjugate inducing characters. -/
theorem conjugate_inducing_characters [Nontrivial δ.Space] :
    ∃ g : G, ∀ x : L, ∃ y : L, (y : G) = g * (x : G) * g⁻¹ ∧ χ y = χ' x := by
  obtain ⟨g,hg⟩ := P.conjugate_on_cartan hR hc δ δ' ν ν' χ χ' hχ hχ' hδ hδ' he hcχ hcχ'
  refine ⟨g, fun x => ?_⟩
  have hi := connectedRealPointsInnerType A G R hR
  let z := R.zeroProjection hi (x : G)
  obtain ⟨X,hX,hx⟩ := R.mem_splitComponent.mp (R.splitProjection hi (x : G)).property
  let a := P.splitPartExp (P.centralSplitInclusion ⟨X,hX⟩)
  have ha : (a : G) = (R.splitProjection hi (x : G) : G) := hx
  have hcen : (a : G) ∈ Subgroup.center G :=
    R.splitComponent_le_center hi (R.exp_mem_splitComponent hX)
  have hx' : (z : G) * (a : G) = (x : G) := by rw [ha]; exact R.zeroProjection_mul_splitProjection hi _
  have hz : (z : G) ∈ L := by
    rw [← mul_inv_cancel_right (z : G) (a : G), hx']
    exact (L).mul_mem x.property ((L).inv_mem a.property)
  let b : L := ⟨z,hz⟩
  have hba : b * a = x := Subtype.ext hx'
  obtain ⟨y,hy,hy'⟩ := hg b z.property
  have hχa : χ a = χ' a := by
    unfold a
    rw [P.character_splitPartExp δ ν χ hχ, P.character_splitPartExp δ' ν' χ' hχ']
    exact P.match_central_exponent hR δ δ' ν ν' he _
  refine ⟨y * a, ?_, ?_⟩
  · rw [Subgroup.coe_mul, hy, ← hba, Subgroup.coe_mul, mul_assoc (g * (b : G)),
      Subgroup.mem_center_iff.mp hcen g⁻¹, mul_assoc, mul_assoc, mul_assoc]
  · rw [map_mul, hy', hχa, ← map_mul, hba]

end Langlands.RealReductive.ParabolicPair
