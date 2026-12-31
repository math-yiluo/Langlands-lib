import Langlands.Stabilization.Global.HeckeLocalProducts
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Global.AdelicLocalModularComparison
import Langlands.Global.TriangularProductMeasure
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Mathlib.MeasureTheory.Function.L2Space

/-! # Correlations on the span of one-place slices -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Analysis

namespace Langlands.Stabilization.Global

universe z

namespace HeckeLocalProducts

section Action
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}

private theorem action (R : TestAction.{z} M Q) (hu : R.PreservesInner)
    (hr : by let := M.measurable; exact M.vol.IsMulRightInvariant)
    (p q : Q) (hp : Continuous p.val) (hk : HasCompactSupport p.val)
    (g : H) (hq : q.val = M.correlation p.val g) :
    R.act q = R.act p ∘L R.π g ∘L (R.act p).adjoint := by
  let := M.measurable
  let := M.borel
  let := M.haar
  have : M.vol.IsMulRightInvariant := hr
  have : M.vol.IsInvInvariant := WeilSiegel.invInvariant_of_biinvariant M.vol
  have hn (a : H) (u : R.V) : ‖R.π a u‖ = ‖u‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner]
  have hm (u : R.V) : AEStronglyMeasurable (fun a => R.π a u) M.vol :=
    (show Continuous (fun a => R.π a u) from
      R.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  let w (a : H) := conj (p.val (a⁻¹ * g))
  have hi : Integrable p.val M.vol := hp.integrable_of_hasCompactSupport hk
  have hw : Integrable w M.vol :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hi.comp_mul_right g).comp_inv
  obtain ⟨hc,hprod⟩ := integratedActionConvolution H R.V M.vol R.π hn hm p.val w hi hw
  have hact : R.act p = integratedIsometricAction M.vol R.π hn hm p.val hi :=
    ContinuousLinearMap.ext fun u => R.integrated p u
  have hinv (a : H) (u v : R.V) :
      Inner.inner ℂ (R.π a u) v = Inner.inner ℂ u (R.π a⁻¹ v) := by
    have he : R.π a (R.π a⁻¹ v) = v := by
      change (R.π a * R.π a⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    simpa only [he] using hu a u (R.π a⁻¹ v)
  have hadj : integratedIsometricAction M.vol R.π hn hm w hw = R.π g ∘L (R.act p).adjoint := by
    refine ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.adjoint_inner_left,
      R.integrated, ← integral_inner (R.integrable p _), integratedIsometricAction_apply]
    have hiw := isometricActionIntegrand_integrable M.vol R.π hn hm w hw u
    rw [← inner_conj_symm, ← integral_inner hiw, ← integral_conj,
      ← integral_div_left_eq_self (fun a => conj (Inner.inner ℂ v (w a • R.π a u))) M.vol g]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a => ?_
    dsimp only [w]
    rw [inner_conj_symm, inner_smul_left, hinv, inner_smul_right, div_eq_mul_inv,
      mul_inv_rev, inv_inv, inv_mul_cancel_right, Complex.conj_conj, map_mul]
    rfl
  have hconv : q.val = fun x => ∫ a, p.val a * w (a⁻¹ * x) ∂M.vol := by
    rw [hq]
    funext x
    simp only [HaarData.correlation, w, mul_inv_rev, inv_inv]
  rw [← hact, hadj] at hprod
  rw [← hprod]
  refine ContinuousLinearMap.ext fun u => ?_
  rw [R.integrated, integratedIsometricAction_apply, hconv]

end Action

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {S : Finset (Place F)}

private theorem rightInvariant [LocallyOfFiniteType G.X.hom] (red : IsConnectedReductive G)
    (v : Place F) (M : HaarData (PlaceGroupPoints F G v)) :
    let := M.measurable
    M.vol.IsMulRightInvariant := by
  let : SecondCountableTopology (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).locallyCompactSpace
  let := M.measurable
  let := M.borel
  let := M.haar
  let m := (Measure.haar : Measure (AdelicGroupPoints F G))
  have : m.IsMulRightInvariant := adelicHaarUnimodularity.2 F G red
  apply Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one _ M.vol
  intro a
  rw [← modularCharacter_ofPlace F G v a]
  apply NNReal.coe_injective
  change (Measure.modularCharacterFun (ofPlace F G v a) : ℝ) = 1
  obtain ⟨test,ht⟩ := exists_continuous_nonneg_pos (1 : AdelicGroupPoints F G)
  rw [Measure.modularCharacterFun_eq_haarScalarFactor m,
    Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos _ _ ht,
    map_mul_right_eq_self,
    ← Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos m m ht,
    Measure.haarScalarFactor_self, NNReal.coe_one]

section Tensor
variable {H X Y : Type} [Group H] [TopologicalSpace H]
  [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
  [IsTopologicalGroup H] [IsTopologicalGroup X]
  [IsTopologicalGroup Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y]

private theorem tensor (M : HaarData X) (e : (X × Y) ≃ₜ* H) (p : X → ℂ) (q : Y → ℂ)
    (hq : Continuous q) (hk : HasCompactSupport q) (h1 : q 1 = 1)
    (f : H → ℂ) (hf : ∀ a b, f (e (a,b)) = p a * q b) :
    ∃ (N : HaarData H) (c : ℂ), c ≠ 0 ∧ ∀ g x,
      N.correlation f (e (g,1)) (e (x,1)) = M.correlation p g x * c := by
  let := M.measurable
  let := M.borel
  let := M.haar
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  let ν := (Measure.haar : Measure Y)
  let N : HaarData H := { vol := (M.vol.prod ν).map e }
  have he : MeasurePreserving e (M.vol.prod ν) N.vol := ⟨e.continuous.measurable,rfl⟩
  refine ⟨N, ∫ y, q y * conj (q y) ∂ν, ?_, fun g x => ?_⟩
  · have hk' : HasCompactSupport (fun y => ‖q y‖ ^ 2) := by
      apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport q) from hk)
      intro y hy
      exact subset_tsupport q (fun h => hy (by simp [h]))
    have hn : 0 < ∫ y, ‖q y‖ ^ 2 ∂ν :=
      (hq.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hk'
        (fun _ => sq_nonneg _) (show ‖q 1‖ ^ 2 ≠ 0 by simp [h1])
    simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal]
    exact_mod_cast hn.ne'
  · unfold HaarData.correlation
    rw [← he.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun a => f a * conj (f ((e (x,1))⁻¹ * a * e (g,1)))),
      ← integral_prod_mul (fun a => p a * conj (p (x⁻¹ * a * g))) (fun b => q b * conj (q b))]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    rintro ⟨a,b⟩
    dsimp only
    rw [← map_inv e, ← map_mul e, ← map_mul e]
    simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul, mul_one, hf, map_mul]
    ring

end Tensor

private theorem compact (hz : D.X = ⊥) (f : D.symmetric σ) : HasCompactSupport f.val := by
  obtain ⟨C,hC,h⟩ := f.property.1.2.1
  apply HasCompactSupport.of_support_subset_isCompact hC
  intro x hx
  obtain ⟨y,hy,z,rfl⟩ := h x hx
  have h1 : z.val = 1 := Subgroup.mem_bot.mp (hz.le z.property)
  rwa [h1, mul_one]

private theorem symmetric (hσ : ∀ v x, σ v x = x) {f : AdelicGroupPoints F G → ℂ}
    (hf : f ∈ D.space) : f ∈ D.symmetric σ := by
  refine ⟨hf,fun v x y he h => congrArg f ?_⟩
  apply ext_atPlace F G
  intro t
  by_cases ht : t = v
  · subst t
    exact he.trans (hσ _ _)
  exact h t ht

private theorem unit (P : D.ProductAt σ S) (hz : D.X = ⊥) :
    ∃ p : D.symmetric σ, p.val 1 = 1 := by
  obtain ⟨p,hp⟩ := P.unit
  refine ⟨p,?_⟩
  rw [hp 1 (Subgroup.one_mem _)]
  have ho : ∃ z, D.OutsideShift P.K (finitePlacesIn S) 1 z := by
    refine ⟨1, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro q _
      simp
  rw [HeckeData.outsideValue, dite_eq_left ho]
  have hz' : ho.choose = 1 := Subtype.ext (Subgroup.mem_bot.mp (hz.le ho.choose.property))
  simp [hz']

set_option maxHeartbeats 700000 in
private theorem localize (h : HeckeCorrelationStatement) (red : IsConnectedReductive G)
    (hz : D.X = ⊥) (ht : ∀ x, D.θ x = x) (hσ : ∀ v x, σ v x = x)
    (u : D.symmetric σ) (h1 : u.val 1 = 1) (v : Place F) (hs : D.Splits σ v)
    (M : HaarData (PlaceGroupPoints F G v)) (p : D.localTests σ v) (g : PlaceGroupPoints F G v) :
    Continuous p.val ∧ HasCompactSupport p.val ∧ M.correlation p.val g ∈ D.localTests σ v := by
  let : Smooth G.X.hom := red.smooth
  let J := awayKernel F G {v}
  let : SecondCountableTopology J :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F G) (fun b : J => b.val)
  let : LocallyCompactSpace J := (isClosed_awayKernel F G {v}).locallyCompactSpace
  let : SecondCountableTopology (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (PlaceGroupPoints F G v) :=
    (isClosedEmbedding_ofPlace F G v).locallyCompactSpace
  have hJ (g : AdelicGroupPoints F G) : g ∈ J ↔ atPlace F G v g = 1 := by
    simp only [J, mem_awayKernel, Finset.mem_singleton, forall_eq]
  have hc (a) (b : J) : Commute (ofPlace F G v a) b.val := by
    change _ * _ = _ * _
    apply ext_atPlace F G
    intro t
    simp only [map_mul]
    by_cases ht : t = v
    · subst t
      rw [(hJ _).mp b.property, mul_one, one_mul]
    · rw [atPlace_ofPlace_of_ne F G v t ht, one_mul, mul_one]
  let e := splitMulHomeomorph (atPlace F G v) (ofPlaceContinuous F G v) J
    (atPlace_ofPlace_same F G v) hJ hc
  let q : D.awayTests σ v := ⟨fun b => u.val b.val, by
    apply Submodule.subset_span
    exact ⟨u,1,by simp⟩⟩
  have hq : Continuous q.val := u.property.1.1.1.comp continuous_subtype_val
  have hk : HasCompactSupport q.val :=
    (compact hz u).comp_isClosedEmbedding (isClosed_awayKernel F G {v}).isClosedEmbedding_subtypeVal
  let f := D.prodAt σ v hs p q
  have hf (a b) : f.val (e (a,b)) = p.val a * q.val b :=
    HeckeData.multiplyAt_apply v p.val q.val a b
  have he (a) : e (a,1) = ofPlace F G v a := mul_one _
  have hp : p.val = f.val ∘ ofPlace F G v := by
    funext a
    rw [Function.comp_apply, ← he, hf, show q.val 1 = 1 from h1, mul_one]
  refine ⟨hp.symm ▸ f.property.1.1.1.comp (continuous_ofPlace F G v), ?_, ?_⟩
  · rw [hp]
    exact (compact hz f).comp_isClosedEmbedding (isClosedEmbedding_ofPlace F G v)
  obtain ⟨N,c,hc',hN⟩ := tensor M e p.val q.val hq hk h1 f.val hf
  let w : D.symmetric σ := ⟨_, symmetric hσ (h D N red hz ht f.val f.property.1 (e (g,1)))⟩
  have hw : (fun a => w.val (e (a,1))) ∈ D.localTests σ v :=
    Submodule.subset_span ⟨w,1,rfl⟩
  have heq : M.correlation p.val g = c⁻¹ • (fun a => w.val (e (a,1))) := by
    funext a
    change M.correlation p.val g a = c⁻¹ * N.correlation f.val (e (g,1)) (e (a,1))
    rw [hN, mul_comm (M.correlation _ _ _), inv_mul_cancel_left₀ hc']
  rw [heq]
  exact (D.localTests σ v).smul_mem _ hw

end HeckeLocalProducts

open HeckeLocalProducts

theorem heckeLocalProducts : HeckeLocalProductsStatement.{z} := by
  intro h F _ _ G _ D σ S P red hz ht hσ v M p g
  let : Smooth G.X.hom := red.smooth
  let : SecondCountableTopology (PlaceGroupPoints F G v.val) :=
    (isClosedEmbedding_ofPlace F G v.val).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (PlaceGroupPoints F G v.val) :=
    (isClosedEmbedding_ofPlace F G v.val).locallyCompactSpace
  obtain ⟨u,h1⟩ := HeckeLocalProducts.unit P hz
  obtain ⟨hp,hk,hq⟩ := localize h red hz ht hσ u h1 v.val (P.split v) M p g
  exact ⟨⟨_,hq⟩,rfl,fun R hu => action R hu (rightInvariant red v.val M) p ⟨_,hq⟩ hp hk g rfl⟩

end Langlands.Stabilization.Global
