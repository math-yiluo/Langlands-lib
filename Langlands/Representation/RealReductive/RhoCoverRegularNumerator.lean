import Langlands.Representation.RealReductive.RhoCoverCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.InvariantIntegralNormalizer
import Langlands.Representation.RealReductive.CartanExponentialDiscriminant

/-! # Nonvanishing and central action for regular full Cartan numerators -/
noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.LinearLieGroup
open RealReductiveGroup

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (hI : R.IsInnerType)
  (ht : R.IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ}
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => R.cartanWeylGroup 𝔱
namespace RealReductiveGroup
local notation "hh" => ht.isThetaStableCartan
local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔱 : Set R.zeroGroup)

/-- The fiber of the original differential in the real Cartan Weyl group. -/
def sliceWeylStabilizer [Fintype W] (lam : 𝔱 →ₗ[ℝ] ℂ) : Finset W :=
  Finset.univ.filter fun w => R.sliceWeylRate hI hh lam w = lam

theorem sliceWeylRate_one (lam : 𝔱 →ₗ[ℝ] ℂ) : R.sliceWeylRate hI hh lam 1 = lam := by
  let n : N := (1 : W).out
  have hn : (QuotientGroup.mk n : W) = 1 := Quotient.out_eq' (1 : W)
  rw [QuotientGroup.eq_one_iff] at hn
  change (n : R.zeroGroup) ∈ R.cartanSubgroup 𝔱 at hn
  ext y
  exact congrArg lam (Subtype.ext (R.mem_cartanSubgroup.mp
    ((R.cartanSubgroup 𝔱).inv_mem hn) y y.property))

set_option maxHeartbeats 1300000 in
theorem imaginarySignature_eq_one_of_sliceWeylRate_eq
    (hr : R.IsRegularParameter 𝔱 lam) {Q : Finset (𝔱 →ₗ[ℝ] ℂ)} (hQ : R.IsCartanPositiveSystem 𝔱 Q)
    (w : W) (hw : R.sliceWeylRate hI hh lam w = lam) :
    R.imaginarySignature 𝔱 Q (Q.image (R.normalizerTransport hI hh w.out)) = 1 := by
  obtain ⟨x,hx,hpos⟩ := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 lam hr
  let Q₀ := R.compactCartanPositiveFinset ht x
  have hQ₀ : R.IsCartanPositiveSystem 𝔱 Q₀ := R.isCartanPositiveSystem_compactCartanPositiveFinset ht hx
  have hn := conjSubalgebra_eq_of_mem_normalizer hI hh w.out.property
  have hT : R.normalizerTransport hI hh w.out = ⇑(R.cartanConjForms hn) := by
    funext β
    ext y
    rw [R.cartanConjForms_apply]
    exact congrArg β (Subtype.ext (R.coe_cartanConjLieEquiv_symm hn y).symm)
  have he : R.cartanConjForms hn lam = lam := by rw [← hT]; exact hw
  have hstable : Q₀.image (R.normalizerTransport hI hh w.out) = Q₀ := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hT, show (Q₀ : Set _) = R.positiveRootsOfForm 𝔱 lam from
      (R.coe_compactCartanPositiveFinset ht x).trans hpos.symm,
      ← R.positiveRootsOfForm_cartanConjForms hn ht.2, he]
  rw [imaginarySignature_image_normalizerTransport_eq hI hh hQ₀ hQ, hstable]
  simp [imaginarySignature]

variable {X : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X)
  (C : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (hR : R.IsConnectedRealPoints)
  (h₀ : R.zeroGroup = ⊤) [Fintype (R.cartanWeylGroup 𝔱)]
local notation "P" => R.cartanSlicePositiveRoots B

set_option maxHeartbeats 1200000 in
theorem sum_sliceWeylCoefficient_stabilizer (hr : R.IsRegularParameter 𝔱 lam)
    (η : R.rhoCover 𝔱 P →* ℂˣ) (a : ℂ) :
    ∑ w ∈ sliceWeylStabilizer hI ht lam, R.sliceWeylCoefficient B hI hh η a 1 w =
      ((sliceWeylStabilizer hI ht lam).card : ℂ) * a := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro w hw
  have he := imaginarySignature_eq_one_of_sliceWeylRate_eq hI ht hr
    (R.isCartanPositiveSystem_slice B hh) w (Finset.mem_filter.mp hw).2
  simp [sliceWeylCoefficient, he]

include hI ht hR h₀ C in
set_option maxHeartbeats 2200000 in
theorem exists_nonzero_of_weylAlternatingExpansion (hr : R.IsRegularParameter 𝔱 lam)
    {Θ : R.zeroGroup → ℂ} {η : R.rhoCover 𝔱 P →* ℂˣ} {a : ℂ} (ha : a ≠ 0)
    (hη : R.IsRhoCoverDifferential 𝔱 P η lam) (hf : R.IsWeylAlternatingExpansion 𝔱 P Θ η a) :
    ∃ b : R.cartanSubgroup 𝔱, R.IsRegular (b : G) ∧ Θ b.val ≠ 0 := by
  by_contra! hzero
  let U := (R.cartanSlice 𝔱) ⁻¹' R.regularSet
  have ho : IsOpen U := R.isOpen_regularSet.preimage (R.contMDiff_cartanSlice 𝔱).continuous
  obtain ⟨x,hx,hreg,_⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan ht.1
  have hne : U.Nonempty := ⟨⟨x,hx⟩,hreg⟩
  let c := R.sliceWeylCoefficient B hI hh η a 1
  have he : EqOn (schmidCartanWallExpansion (fun _ : Unit => lam) (fun _ => 0))
      (schmidCartanWallExpansion (R.sliceWeylRate hI hh lam) c) U := by
    intro y hy
    have hy' : R.IsRegular ((1 : G) * R.cartanSlice 𝔱 y) := by rw [one_mul]; exact hy
    let b : R.cartanSubgroup 𝔱 := ⟨(R.fullSliceEquiv h₀).symm (R.cartanSlice 𝔱 y),
      R.mem_cartanSubgroup.mpr (R.cartanSlice_mem_compactCartanSubgroup 𝔱 ht.1 y).2⟩
    have he := R.cartanSliceNumerator_of_weylAlternatingExpansion B hI hh C hR h₀ hη hf 1 y hy'
    change _ * Θ ((R.fullSliceEquiv h₀).symm ((1 : G) * R.cartanSlice 𝔱 y)) = _ at he
    rw [one_mul, show Θ ((R.fullSliceEquiv h₀).symm (R.cartanSlice 𝔱 y)) = 0 from hzero b hy,
      mul_zero] at he
    exact (show schmidCartanWallExpansion (fun _ : Unit => lam) (fun _ => 0) y = 0 by
      simp [schmidCartanWallExpansion]).trans he
  have hz : (0 : ℂ) = ∑ w ∈ sliceWeylStabilizer hI ht lam, c w :=
    wallCoefficient_eq_sum_of_eqOn _ _ _ _ (fun _ _ _ => Subsingleton.elim _ _) ho hne he ()
  have hmem : (1 : W) ∈ sliceWeylStabilizer hI ht lam :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, sliceWeylRate_one hI ht lam⟩
  have hcard := (Finset.card_pos.mpr (show (sliceWeylStabilizer hI ht lam).Nonempty from ⟨1,hmem⟩)).ne'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard) ha (hz.trans
    (sum_sliceWeylCoefficient_stabilizer hI ht B hr η a)).symm

include hI C hR h₀ in
set_option maxHeartbeats 1500000 in
/-- The nonzero scalar and regular differential determine the central character
without requiring a separately supplied nonvanishing value. -/
theorem centralCharacter_of_regularWeylNumerator
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hX : IsRealRegular H X) (hr : R.IsRegularParameter 𝔱 lam)
    {Θ : R.zeroGroup → ℂ} {η : R.rhoCover 𝔱 P →* ℂˣ} {a : ℂ} (ha : a ≠ 0)
    (hη : R.IsRhoCoverDifferential 𝔱 P η lam) (hf : R.IsWeylAlternatingExpansion 𝔱 P Θ η a)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G}
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.cartanSliceParameterCharacter ht.1 (R.cartanSliceForm 𝔱 lam)) := by
  obtain ⟨b,hb,hne⟩ := exists_nonzero_of_weylAlternatingExpansion hI ht B C hR h₀ hr ha hη hf
  exact hasSpecifiedInfinitesimalCharacter_of_weylAlternatingExpansion hI ht B hX C hR h₀
    hr hη hf b hb hne hirr hunit hΘ

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (T : R.RealCartanRootTriple h α) (hcart : R.IsThetaStableCartan h)
  (hα : R.IsRealCartanRoot h α) {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
local notation "k" => T.inverseCayleyCartan (And.left hcart)
local notation "K" => R.cartanSliceSubalgebra k

include hb hR in
set_option maxHeartbeats 3200000 in
/-- The full Cartan alternating formula with nonzero scalar and regular
differential determines the matched split and compact formulas. -/
theorem exists_matchedWallCoefficients_of_regularNumerator
    [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
    [Fintype (R.cartanWeylGroup k)] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hu : R.IsCompactCartan k) {U : R.cartanSliceSubalgebra h}
    (A : SortedWeightBasis (R.cartanSliceSubalgebra h) U)
    (hU : IsRealRegular (R.cartanSliceSubalgebra h) U) (E : WeightBasis (R.cartanSliceSubalgebra h))
    {Y : K} (D : SortedWeightBasis K Y) (hY : IsRealRegular K Y) (F : WeightBasis K)
    {lam' : k →ₗ[ℝ] ℂ} (hr : R.IsRegularParameter k lam')
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G}
    {Θ : R.zeroGroup → ℂ} (hirr : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    {η : R.rhoCover k (R.cartanSlicePositiveRoots D) →* ℂˣ} {a : ℂ} (ha : a ≠ 0)
    (hg : R.IsGenuineRhoCoverCharacter k (R.cartanSlicePositiveRoots D) η)
    (hη : R.IsRhoCoverDifferential k (R.cartanSlicePositiveRoots D) η lam')
    (hf : R.IsWeylAlternatingExpansion k (R.cartanSlicePositiveRoots D) Θ η a) :
    ∃ q : R.rhoCover k (R.cartanSlicePositiveRoots D), q.val.1 = T.compactWallPoint hcart hα hb ∧
      T.HasMatchedWallCoefficients hcart hα (T.splitWallParameter hcart lam') b
        (Θ ∘ (R.fullSliceEquiv h₀).symm) A E D F
        (T.rhoCoverWallCoefficient hcart (T.splitWallParameter hcart lam') hI lam' D η a q) := by
  have hunit : π.IsUnitary := fun g => hd.1 ⟨g, h₀.ge trivial⟩
  have hχ := centralCharacter_of_regularWeylNumerator hI hu D F hR h₀ hY hr ha hη hf hirr hunit hΘ
  exact T.exists_matchedWallCoefficients_of_genuine hcart hα hb hI lam' D hR h₀ hu A hU E hY F
    hr hirr hd hΘ hχ hg hη hf

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
