import Langlands.Shimura.PEL.HarrisNormOneCoefficientIntegrabilityStrictReduction
import Langlands.Shimura.PEL.HarrisNormOneWeylWeightTransfer
import Langlands.Shimura.Unitary.HarrisRegularCartanCover
import Langlands.Shimura.Unitary.HarrisRegularHaar
import Langlands.Shimura.Unitary.HarrisSplitWeylIntegrability

/-! # The weighted Weyl integral on the Harris norm-one slice -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.BaseChange
open scoped Classical ENNReal

private theorem lintegral_harrisUnitaryWeylWeight_lt_top {r : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] {d : I}
    [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
    [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]
    (μ : Measure (HarrisUnitaryGroup (r + 2) I d)) [μ.IsHaarMeasure]
    (η : ℝ) (hη : 0 < η) :
    (∫⁻ y, harrisUnitaryWeylWeight (-(((r : ℝ) + 1 + η) / 2)) y ∂μ) < ∞ := by
  let R := harrisUnitaryRegularSet (r + 2) I d
  let E := harrisEllipticRegularImage (r + 1) I d
  let S := harrisSplitRegularImage r I d
  let w := harrisUnitaryWeylWeight (I := I) (d := d) (r := r + 1) (-(((r : ℝ) + 1 + η) / 2))
  have hR : R ⊆ E ∪ S := harrisRegularCartanCover
  have hnull : μ Rᶜ = 0 := harrisRegularHaar μ
  have hrestrict : μ.restrict R = μ := restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  have hE : (∫⁻ y in E, w y ∂μ) < ∞ := harrisEllipticWeylIntegrability μ inferInstance η hη
  have hS : (∫⁻ y in S, w y ∂μ) < ∞ := harrisSplitWeylIntegrability μ inferInstance η hη
  change (∫⁻ y, w y ∂μ) < ∞
  rw [← hrestrict] at ⊢
  have hle : (∫⁻ y in R, w y ∂μ) ≤ (∫⁻ y in E, w y ∂μ) + (∫⁻ y in S, w y ∂μ) :=
    (lintegral_mono_set hR).trans (lintegral_union_le w E S)
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hE, hS⟩)

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ

private local instance : Fintype I := Fintype.ofFinite I

private theorem harrisNormOneWeylWeight_chart {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (D' : CentralSimpleUnitaryData E F A (r + 2))
    (C' : HarrisSignatureCharts D'.toSecondKindInvolution (r + 2) Φ)
    (e : I ≃ J) (s : ℝ) (g : normOneUnitary D'.rationalInvolution) :
    harrisNormOneWeylWeight D' C' (fun H => ENNReal.ofReal (H ^ s)) g.val =
      harrisUnitaryWeylWeight s (harrisUnitaryPlaceReindex e (harrisNormOneUnitaryEquiv D' C' g)) := by
  let g' := harrisUnitaryPlaceReindex e (harrisNormOneUnitaryEquiv D' C' g)
  have hmat (j : J) : harrisUnitaryMatrix g' j =
      pointMatrices D' C' g.val.val (e.symm j) := rfl
  have hunit (j : J) : harrisUnitaryComponentUnit g' j =
      pointMatrixUnitAt D' C' g.val.val (e.symm j) := Units.ext (hmat j)
  have hheight : harrisRankOneSquaredHeight (harrisUnitaryComponent (e C'.distinguished) g') =
      ∑ i, ∑ j, ‖pointMatrices D' C' g.val.val C'.distinguished i j‖ ^ 2 := by
    change harrisRankOneSquaredHeight (harrisUnitaryMatrix g' (e C'.distinguished)) = _
    simp only [hmat, Equiv.symm_apply_apply, harrisRankOneSquaredHeight, Complex.normSq_eq_norm_sq]
  have hdisc : harrisUnitaryAbsoluteDiscriminant g' =
      ∏ τ : I, ‖weylDiscriminant (pointMatrixUnitAt D' C' g.val.val τ)‖ := by
    simp only [harrisUnitaryAbsoluteDiscriminant, hunit]
    exact Fintype.prod_equiv e.symm _ _ fun j => rfl
  change harrisNormOneWeylWeight D' C' (fun H => ENNReal.ofReal (H ^ s)) g.val =
    harrisUnitaryWeylWeight s g'
  simp only [harrisNormOneWeylWeight, harrisUnitaryWeylWeight, harrisUnitaryHeightWeight,
    hheight, hdisc]

/-- The inverse square root of the placewise absolute Weyl discriminant,
weighted by a squared height power with any positive excess, has finite Haar integral. -/
theorem harrisNormOneExcessWeightedWeylDiscriminantIntegrability :
    HarrisNormOneExcessWeightedWeylDiscriminantIntegrabilityStatement D C := by
  obtain ⟨r, hr⟩ : ∃ r, n = r + 2 := ⟨n - 2, by have := D.rank_gt_one; omega⟩
  subst n
  intro μ hμ η hη
  let : μ.IsHaarMeasure := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let G := normOne D.rationalInvolution
  let U := normOneUnitary D.rationalInvolution
  let : SecondCountableTopology G := secondCountableTopology_normOne D.rationalInvolution
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let p := -(((r : ℝ) + 1 + η) / 2)
  let W (H : ℝ) := ENNReal.ofReal (H ^ p)
  have hW : Measurable W := by
    have hc : ContinuousOn (fun H : ℝ => H ^ p) ({0} : Set ℝ)ᶜ := fun H hH =>
      (Real.continuousAt_rpow_const H p (Or.inl hH)).continuousWithinAt
    exact (hc.measurable_of_countable_compl (by simp)).ennreal_ofReal
  let f := harrisNormOneWeylWeight D C W
  let J := Fin (Fintype.card I)
  let e : I ≃ J := Fintype.equivFin I
  let G' := HarrisUnitaryGroup (r + 2) J (e C.distinguished)
  let : MeasurableSpace G' := borel G'
  let : BorelSpace G' := ⟨rfl⟩
  let a : U ≃ₜ* G' := (harrisNormOneUnitaryEquiv D C).trans (harrisUnitaryPlaceReindex e)
  let μU := μ.comap U.subtype
  let ν := μU.map a
  let : μU.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary D.rationalInvolution μ
  let : ν.IsHaarMeasure := a.isHaarMeasure_map μU
  let w : G' → ℝ≥0∞ := harrisUnitaryWeylWeight p
  have hfinite : (∫⁻ g in (U : Set G), f g ∂μ) < ∞ := by
    rw [← lintegral_subtype_comap (isOpen_normOneUnitary D.rationalInvolution).measurableSet]
    have he (g : U) : f g.val = w (a g) := harrisNormOneWeylWeight_chart D C e p g
    simp only [he]
    change (∫⁻ g : U, w (a g) ∂μU) < ∞
    have hmap := a.toHomeomorph.measurableEmbedding.lintegral_map (μ := μU) w
    change (∫⁻ y, w y ∂ν) = (∫⁻ g : U, w (a g) ∂μU) at hmap
    rw [← hmap]
    exact lintegral_harrisUnitaryWeylWeight_lt_top ν η hη
  have h := harrisNormOneWeylWeightTransfer D C μ hμ W hW
  have htop : (∫⁻ g, f g ∂μ) < ∞ := h.trans_lt (ENNReal.add_lt_top.mpr ⟨hfinite, hfinite⟩)
  have hp : p = -((((r + 2 : ℕ) : ℝ) - 1 + η) / 2) := by dsimp [p]; push_cast; ring
  have hprod (g : G) : (∏ τ : I, ‖weylDiscriminant (pointMatrixUnitAt D C g.val τ)‖) =
      harrisAbsoluteWeylDiscriminant D C g.val := by
    unfold harrisAbsoluteWeylDiscriminant
    exact Finset.prod_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)
  simpa only [f, harrisNormOneWeylWeight, W, hp, harrisNormOneSquaredHeight, hprod] using htop

end Langlands.Shimura.KottwitzReal
