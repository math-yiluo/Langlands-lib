import Langlands.Representation.RealReductive.CayleyCartanLeviFamily
import Langlands.Representation.RealReductive.CayleyInducedTrace
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof

/-! # A Cartan criterion for the character sum of imaginary induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {ρ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {Θ : P.zeroLevi.zeroGroup → ℂ}

namespace IsInducingCharacter
variable (hΘ : P.IsInducingCharacter ρ Θ) (hR : R.IsConnectedRealPoints) (ν : P.ComplexDual)
include hΘ hR

theorem conj (g t : R.zeroGroup) :
    P.inducedCharacter Θ ν (t * g * t⁻¹) = P.inducedCharacter Θ ν g := by
  obtain ⟨μ,hμ,h⟩ := hΘ
  exact P.inducedCharacter_conj Θ ν hR (inducingCharacterTermInvariance R hR P ρ μ hμ 1 Θ h ν) g t

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (F : P.CartanLeviFamily 𝔥)

theorem numerator_eq (y : R.cartanSubgroup 𝔥) (hy : R.IsRegular (y : G))
    (hc : Subgroup.centralizer {(y : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥) :
    F.numerator Θ ν y = (Real.sqrt |R.weylDiscriminant (y : G)| : ℂ) *
      P.inducedCharacter Θ ν y.val := by
  obtain ⟨μ,hμ,h⟩ := hΘ
  exact F.numerator_eq hR h ν y hy hc

theorem continuousOn_numerator :
    ContinuousOn (F.numerator Θ ν) {y : R.cartanSubgroup 𝔥 | R.IsRegular (y : G)} := by
  obtain ⟨μ,hμ,h⟩ := hΘ
  exact F.family.continuousOn_cartanInducingSum hR h
end IsInducingCharacter

variable (P) (ν : P.ComplexDual) {n : ℕ} (Q : Fin n → ParabolicPair R)
  (η : (a : Fin n) → (Q a).ComplexDual)
  {σ : (a : Fin n) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup}
  {Φ : (a : Fin n) → (Q a).zeroLevi.zeroGroup → ℂ}

/-- Equality of the finite sums of inducing terms on all θ-stable Cartans.
This includes regular points with extra centralizing components. -/
def HasCartanNumeratorSum (Θ : P.zeroLevi.zeroGroup → ℂ)
    (Φ : (a : Fin n) → (Q a).zeroLevi.zeroGroup → ℂ) : Prop :=
  ∀ {𝔥 : LieSubalgebra ℝ R.lieAlgebra}, R.IsThetaStableCartan 𝔥 →
    ∀ (F : P.CartanLeviFamily 𝔥) (B : ∀ a, (Q a).CartanLeviFamily 𝔥) (y : R.cartanSubgroup 𝔥),
      R.IsRegular (y : G) → F.numerator Θ ν y = ∑ a, (B a).numerator (Φ a) (η a) y

section Compare
variable (hR : R.IsConnectedRealPoints) (hΘ : P.IsInducingCharacter ρ Θ)
  (hΦ : ∀ a, (Q a).IsInducingCharacter (σ a) (Φ a))
include hR hΘ hΦ

/-- A finite comparison on Cartans implies the literal density identity
at every strongly regular point of the norm-one subgroup. -/
theorem inducedCharacter_eq_sum_of_stronglyRegular (h : P.HasCartanNumeratorSum ν Q η Θ Φ)
    (g : R.zeroGroup) (hg : R.IsStronglyRegular g) :
    P.inducedCharacter Θ ν g = ∑ a, (Q a).inducedCharacter (Φ a) (η a) g := by
  have hI := connectedRealPointsInnerType A G R hR
  obtain ⟨t,ht⟩ := R.exists_thetaStable_fixed_of_innerType hI hg.1
  let z := t * g * t⁻¹
  have hz : R.IsStronglyRegular z := R.isStronglyRegular_conj t hg
  let 𝔥 := R.fixedSubalgebra (z : G)
  let y : R.cartanSubgroup 𝔥 := ⟨z,R.mem_cartanSubgroup_fixedSubalgebra z⟩
  let F : P.CartanLeviFamily 𝔥 := Classical.choice (P.nonempty_cartanLeviFamily hR ht)
  let B (a : Fin n) : (Q a).CartanLeviFamily 𝔥 :=
    Classical.choice ((Q a).nonempty_cartanLeviFamily hR ht)
  have hn := h ht F B y hz.1
  have hD : (Real.sqrt |R.weylDiscriminant (y : G)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hz.1))
  apply mul_left_cancel₀ hD
  rw [← hΘ.conj hR ν g t, ← hΘ.numerator_eq hR ν F y hz.1 hz.2, hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (hΦ a).conj hR (η a) g t]
  exact (hΦ a).numerator_eq hR (η a) (B a) y hz.1 hz.2

set_option maxHeartbeats 1400000 in
/-- Comparing the finite Cartan sums on the whole regular locus is equivalent
to comparing the induced densities almost everywhere. -/
theorem hasCartanNumeratorSum_iff_ae (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    P.HasCartanNumeratorSum ν Q η Θ Φ ↔
      ∀ᵐ g ∂μ, P.inducedCharacter Θ ν g = ∑ a, (Q a).inducedCharacter (Φ a) (η a) g := by
  constructor
  · intro h
    filter_upwards [R.ae_isStronglyRegular_zeroGroup hR μ] with g hg
    exact P.inducedCharacter_eq_sum_of_stronglyRegular ν Q η hR hΘ hΦ h g hg
  intro hae 𝔥 hh F B
  let D (g : R.zeroGroup) := P.inducedCharacter Θ ν g - ∑ a, (Q a).inducedCharacter (Φ a) (η a) g
  have hD : ∀ g t : R.zeroGroup, D (t * g * t⁻¹) = D g := by
    intro g t
    unfold D
    rw [hΘ.conj hR ν g t]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun a _ => (hΦ a).conj hR (η a) g t)
  have hzero : (fun _ => (0 : ℂ)) =ᵐ[μ] D := by
    filter_upwards [hae] with g hg
    exact (sub_eq_zero.mpr hg).symm
  let := R.locallyCompactSpace_zeroGroup
  let := R.t2Space
  let : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let μH : Measure (R.cartanSubgroup 𝔥) := Measure.haar
  have hcart := ae_cartanSubgroup_of_ae_eq hR hh μ μH continuousOn_const hD hzero
  let U := {y : R.cartanSubgroup 𝔥 | R.IsRegular (y : G)}
  have hi : Continuous (fun y : R.cartanSubgroup 𝔥 => (y : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen U := R.isOpen_regularSet.preimage hi
  let L (y : R.cartanSubgroup 𝔥) := ∑ a, (B a).numerator (Φ a) (η a) y
  have hl : ContinuousOn L U := continuousOn_finsetSum _
    fun a _ => (hΦ a).continuousOn_numerator hR (η a) (B a)
  suffices he : F.numerator Θ ν =ᵐ[μH.restrict U] L from
    fun _ hy => Measure.eqOn_open_of_ae_eq he ho (hΘ.continuousOn_numerator hR ν F) hl hy
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [hcart, R.ae_centralizer_le_cartanSubgroup hR hh.1 μH] with y he hc hy
  have hsum := sub_eq_zero.mp (he hy).symm
  unfold L
  rw [hΘ.numerator_eq hR ν F y hy hc, hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => ((hΦ a).numerator_eq hR (η a) (B a) y hy hc).symm
end Compare

set_option maxHeartbeats 1600000 in
/-- With matching central exponents, the Cartan comparison is equivalent
to the ordinary character identity for product Haar measure. -/
theorem hasCartanNumeratorSum_iff_globalCharacterSum [MeasurableSpace G] [BorelSpace G]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μA : Measure R.splitComponent) [μA.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hd : P.IsBasicData ρ ν)
    (hσ : ∀ a, (Q a).IsBasicData (σ a) (η a))
    (hc : ∀ a X, η a ((Q a).centralSplitInclusion X) = ν (P.centralSplitInclusion X))
    (hΘ : P.IsInducingCharacter ρ Θ) (hΦ : ∀ a, (Q a).IsInducingCharacter (σ a) (Φ a)) :
    P.HasCartanNumeratorSum ν Q η Θ Φ ↔
      HasGlobalCharacterSum R (splitProductMeasure μ μA) (P.normalizedInduction ρ ν)
        (fun a => (Q a).normalizedInduction (σ a) (η a)) := by
  rw [P.hasCartanNumeratorSum_iff_ae ν Q η hR hΘ hΦ μ]
  refine ⟨P.hasGlobalCharacterSum_of_inducedCharacter_ae ρ ν μ μA Q σ η hR hd hσ hc hΘ hΦ, ?_⟩
  intro hg
  have hI := connectedRealPointsInnerType A G R hR
  let χ := P.inductionTestCharacter ν
  have hχ : Continuous χ := P.continuous_inductionTestCharacter ν
  have hact := P.hasSplitCharacter_of_centralExponent ν hI P ρ ν (fun _ => rfl)
  obtain ⟨hm,havg,_⟩ := splitAverageTrace.{u,v,max v w} A G R hI μ μA
  obtain ⟨_,hlift,htrace⟩ := havg χ hχ
  have hπ := P.hasGlobalCharacter_normalizedInduction ρ ν hI hd.isIrreducible hd.isUnitary
    (splitProductMeasure μ μA)
  obtain ⟨μM,hμM,hM⟩ := hΘ
  refine ae_eq_of_hasTraceOn hI (P.normalizedInduction ρ ν) χ (Units.continuous_iff.mp hχ).1 μ
    (inducedCharacterDistribution R hR P ρ ν hd μM hμM 1 Θ hM χ hact μ inferInstance) ?_
  intro f hf
  obtain ⟨F,hF⟩ := hlift ⟨f,hf⟩
  change splitAverage χ μA F = f at hF
  subst f
  have ht (a : Fin n) := (Q a).character_eq_inducedCharacter_integral (σ a) (η a) μ μA hR
    (hσ a) (hΦ a) χ hχ (P.hasSplitCharacter_of_centralExponent ν hI _ _ _ (hc a)) F
  have hs := (htrace _ hact F _).mp (hπ.2.1 F)
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun a _ => (ht a).1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (ht a).1)]
  rw [hg F,finiteCharacterSum] at hs
  simpa only [(fun a => (ht a).2)] using hs

/-- A criterion using only finite sums on Cartans, central exponents, fine
data and a dimension bound. The ambient group may have split center. -/
theorem hasCayleyDecomposition_of_cartanNumerator_count
    (hR : R.IsConnectedRealPoints) (hd : P.IsBasicData ρ ν) (hν : ∀ X, (ν X).re = 0)
    (hf : ∀ a, (Q a).IsFineBasicData (σ a) (η a) ∧ ∀ X, (η a X).re = 0)
    (hc : ∀ a X, η a ((Q a).centralSplitInclusion X) = ν (P.centralSplitInclusion X))
    (hΘ : P.IsInducingCharacter ρ Θ) (hΦ : ∀ a, (Q a).IsInducingCharacter (σ a) (Φ a))
    (he : P.HasCartanNumeratorSum ν Q η Θ Φ)
    (hcount : Module.finrank ℂ (P.normalizedInduction ρ ν).commutant ≤ n) :
    P.HasCayleyDecomposition ρ ν := by
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := Measure.haar
  exact P.hasCayleyDecomposition_of_inducedCharacter_count ρ ν μ Q σ η hR hd hν hf
    ⟨hc,Θ,Φ,hΘ,hΦ,(P.hasCartanNumeratorSum_iff_ae ν Q η hR hΘ hΦ μ).mp he⟩ hcount

end Langlands.RealReductive.ParabolicPair
