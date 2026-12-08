import Langlands.Covering.CentralCoverRightConvolutionDifferentiation

/-! # Finite-level averaging of covering convolution equations -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped BigOperators CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (InfinitePlotSmoothFunctions)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {L : Subgroup E}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "μ" => coverHaarMeasure hπ

private def levelAverage (J : Subgroup L) [Fintype (L ⧸ J)] (h : E → ℂ) (x : E) : ℂ :=
  (Fintype.card (L ⧸ J) : ℂ)⁻¹ * ∑ q : L ⧸ J, h (q.out.val⁻¹ * x)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem levelAverage_leftInvariant (J : Subgroup L) [Fintype (L ⧸ J)] {h : E → ℂ}
    (hJ : ∀ a : J, ∀ x, h (a.val.val * x) = h x) :
    IsLeftInvariantUnder L (levelAverage J h) := by
  intro l hl x
  let l' : L := ⟨l, hl⟩
  unfold levelAverage
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm (l'⁻¹)) _ _ fun q => ?_
  let q' : L ⧸ J := l'⁻¹ • q
  have hmk : (QuotientGroup.mk q'.out : L ⧸ J) = QuotientGroup.mk (l'⁻¹ * q.out) := by
    rw [QuotientGroup.out_eq']
    change l'⁻¹ • q = _
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  let a : J := ⟨q'.out⁻¹ * (l'⁻¹ * q.out), QuotientGroup.eq.mp hmk⟩
  change h (q.out.val⁻¹ * (l * x)) = h (q'.out.val⁻¹ * x)
  rw [← hJ a (q.out.val⁻¹ * (l * x))]
  congr 1
  simp only [a, Subgroup.coe_mul, Subgroup.coe_inv, l']
  group

omit [LocallyOfFiniteType G.X.hom] in
include hπ in
private theorem levelAverage_testFunction (J : Subgroup L) [Fintype (L ⧸ J)] {h : E → ℂ}
    (hh : IsCoverTestFunction π h) (hL : IsFiniteLevelSubgroup π L)
    (hJ : ∀ a : J, ∀ x, h (a.val.val * x) = h x) :
    IsCoverTestFunction π (levelAverage J h) := by
  let := hπ.t2Space
  obtain ⟨M, hM, hRight⟩ := hh.1.2.2
  refine ⟨⟨?_, ?_, M, hM, ?_⟩, ?_, L, hL, levelAverage_leftInvariant J hJ⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun q _ =>
      hh.1.1.comp (continuous_const.mul continuous_id))
  · intro x
    choose s hs using fun q : L ⧸ J => hh.1.2.1 (q.out.val⁻¹ * x)
    refine ⟨((Fintype.card (L ⧸ J) : ℂ)⁻¹ • ∑ q, s q : InfinitePlotSmoothFunctions F G), ?_⟩
    have hnear := (Finset.univ : Finset (L ⧸ J)).eventually_all.mpr fun q _ => hs q
    filter_upwards [hnear] with y hy t ht
    simp only [levelAverage, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [← mul_assoc, hy q (Finset.mem_univ _) t ht]
  · intro l hl x
    unfold levelAverage
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [← mul_assoc, hRight l hl]
  · refine HasCompactSupport.intro (K := ⋃ q : L ⧸ J,
      (fun z => q.out.val * z) '' tsupport h)
      (isCompact_iUnion fun q => hh.2.1.image (continuous_const.mul continuous_id)) ?_
    intro x hx
    unfold levelAverage
    rw [Finset.sum_eq_zero, mul_zero]
    intro q _
    apply image_eq_zero_of_notMem_tsupport
    intro hq
    exact hx (mem_iUnion.mpr ⟨q, q.out.val⁻¹ * x, hq, mul_inv_cancel_left _ _⟩)

private theorem coverRightConvolution_levelAverage (J : Subgroup L) [Fintype (L ⧸ J)]
    {h f : E → ℂ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hf : LocallyIntegrable f μ) (x : E) :
    coverRightConvolution hπ (levelAverage J h) f x =
      (Fintype.card (L ⧸ J) : ℂ)⁻¹ * ∑ q : L ⧸ J, coverRightConvolution hπ h f (x * q.out.val) := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  simp only [coverRightConvolution, levelAverage, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← integral_mul_left_eq_self («μ» := μ)
      (fun a => h (q.out.val⁻¹ * a) * f (x * a)) q.out.val]
    simp only [inv_mul_cancel_left]
  · intro q _
    exact coverRightConvolution_integrable hπ (hh.comp (continuous_const.mul continuous_id))
      (hc.comp_homeomorph (Homeomorph.mulLeft q.out.val⁻¹)) hf x

/-- Averaging a finite family of test kernels at a compact finite level preserves
every convolution equation on right-invariant locally integrable inputs. -/
def CoverConvolutionLevelAverageStatement : Prop :=
  ∀ (hπ : IsFiniteCentralCovering π) (L : Subgroup E),
    IsFiniteLevelSubgroup π L → IsCompact (L : Set E) →
  ∀ (I : Type w) [Fintype I] (h : I → E → ℂ), (∀ i, IsCoverTestFunction π (h i)) →
  ∃ h' : I → E → ℂ, (∀ i, IsCoverTestFunction π (h' i) ∧ IsLeftInvariantUnder L (h' i)) ∧
    ∀ (f : E → ℂ), LocallyIntegrable f (coverHaarMeasure hπ) → IsRightInvariantUnder L f →
      ∀ (b : I → ℂ) (c : ℂ),
        (∀ x, ∑ i, b i * coverRightConvolution hπ (h i) f x = c * f x) →
        ∀ x, ∑ i, b i * coverRightConvolution hπ (h' i) f x = c * f x

theorem coverConvolutionLevelAverage : CoverConvolutionLevelAverageStatement (π := π) := by
  classical
  intro hπ L hL hLc I _ h hh
  choose M hM hInv using fun i => (hh i).2.2
  let R (i : I) := (M i).subgroupOf L
  have hRo (i : I) : IsOpen (R i : Set L) := by
    obtain ⟨U, hU, hUM⟩ := (hM i).2
    have hpre : Subtype.val ⁻¹' U ∈ 𝓝 (1 : L) :=
      (continuous_subtype_val.tendsto' 1 1 rfl) hU
    apply (R i).isOpen_of_mem_nhds (g := (1 : L))
    exact mem_of_superset hpre fun y hy => hUM y.val hy (hL.1 y.val y.property)
  let J := ⨅ i, R i
  have hJo : IsOpen (J : Set L) := by
    change IsOpen ((⨅ i, R i : Subgroup L) : Set L)
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hRo
  let : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  let : Finite (L ⧸ J) := Subgroup.quotient_finite_of_isOpen J hJo
  let : Fintype (L ⧸ J) := Fintype.ofFinite _
  have hJ (i : I) (a : J) (x : E) : h i (a.val.val * x) = h i x :=
    hInv i a.val.val (Subgroup.mem_iInf.mp a.property i) x
  refine ⟨fun i => levelAverage J (h i), fun i =>
    ⟨levelAverage_testFunction hπ J (hh i) hL (hJ i), levelAverage_leftInvariant J (hJ i)⟩, ?_⟩
  intro f hf hfL b c heq x
  simp only [fun i => coverRightConvolution_levelAverage hπ J (hh i).1.1 (hh i).2.1 hf x]
  let n₀ : ℂ := Fintype.card (L ⧸ J)
  calc
    _ = n₀⁻¹ * ∑ q : L ⧸ J, ∑ i, b i * coverRightConvolution hπ (h i) f (x * q.out.val) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
    _ = c * f x := by
      simp only [heq, hfL _ (Subtype.prop _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hn : n₀ ≠ 0 := by
        let : Nonempty (L ⧸ J) := ⟨QuotientGroup.mk (1 : L)⟩
        change (Fintype.card (L ⧸ J) : ℂ) ≠ 0
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (L ⧸ J)).ne'
      change n₀⁻¹ * (n₀ * (c * f x)) = c * f x
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end Langlands.Covering.CentralCover
