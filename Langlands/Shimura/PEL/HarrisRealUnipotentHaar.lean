import Langlands.Shimura.PEL.HarrisRealUnipotentBCH
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Haar measure and displacement on the real unipotent radical -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open scoped Classical TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

private theorem measurePreserving_submoduleShear {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [IsAddHaarMeasure μ]
    (Z : Submodule ℝ V) (q : V → Z) (hq : Measurable q)
    (hconst : ∀ (x : V) (z : Z), q (x + (z : V)) = q x) :
    MeasurePreserving (fun x => x + (q x : V)) μ μ := by
  let eV := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let : SecondCountableTopology V := eV.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace V := eV.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  obtain ⟨W, hW⟩ := Z.exists_isCompl
  let e := (Submodule.prodEquivOfIsCompl W Z hW.symm).toContinuousLinearEquiv
  let : LocallyCompactSpace W := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ W
  let : LocallyCompactSpace Z := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ Z
  let eW := (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv.toHomeomorph
  let eZ := (Module.finBasis ℝ Z).equivFun.toContinuousLinearEquiv.toHomeomorph
  let : SecondCountableTopology W := eW.secondCountableTopology
  let : SecondCountableTopology Z := eZ.secondCountableTopology
  let : SigmaCompactSpace W := eW.isClosedEmbedding.sigmaCompactSpace
  let : SigmaCompactSpace Z := eZ.isClosedEmbedding.sigmaCompactSpace
  let νW : Measure W := addHaar
  let νZ : Measure Z := addHaar
  let ν := (νW.prod νZ).map e
  let S : W × Z → W × Z := fun x => (x.1, q (x.1 : V) + x.2)
  let T : V → V := fun x => x + (q x : V)
  have hS : MeasurePreserving S (νW.prod νZ) (νW.prod νZ) :=
    (MeasurePreserving.id νW).skew_product
      (((hq.comp measurable_subtype_coe).comp measurable_fst).add measurable_snd)
      (Filter.Eventually.of_forall fun x => (measurePreserving_add_left νZ (q (x : V))).map_eq)
  have hT : Measurable T := measurable_id.add (measurable_subtype_coe.comp hq)
  have hcomp : T ∘ e = e ∘ S := by
    funext x
    change (↑x.1 : V) + ↑x.2 + ↑(q (↑x.1 + ↑x.2)) = ↑x.1 + ↑(q (↑x.1) + x.2)
    rw [hconst, Submodule.coe_add]
    abel
  have hmap : MeasurePreserving T ν ν := by
    refine ⟨hT, ?_⟩
    change ((νW.prod νZ).map e).map T = (νW.prod νZ).map e
    rw [Measure.map_map hT e.continuous.measurable, hcomp,
      ← Measure.map_map e.continuous.measurable hS.measurable, hS.map_eq]
  have : IsAddHaarMeasure ν := e.isAddHaarMeasure_map _
  rw [isAddLeftInvariant_eq_smul μ ν]
  refine ⟨hT, ?_⟩
  rw [Measure.map_smul _ hT.aemeasurable, hmap.map_eq]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "P" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "𝔫" => harrisRealWittPositive D C
local notation "Z" => (LieAlgebra.center ℝ (𝔫 : Type _)).toSubmodule
local notation "expN" => harrisRealUnipotentExp D C

private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsModuleTopology ℝ B := ⟨rfl⟩
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B
private local instance : ContinuousSMul ℝ B := ModuleTopology.continuousSMul ℝ B

private local instance : IsTopologicalAddGroup (𝔫 : Type _) := by
  let e : (𝔫 : Type _) →+ B :=
    { toFun := fun X => (X.val : B)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply IsInducing.isTopologicalAddGroup e
  change IsInducing (fun X : 𝔫 => (X.val : B))
  exact IsInducing.subtypeVal.comp IsInducing.subtypeVal

private local instance : ContinuousSMul ℝ (𝔫 : Type _) :=
  inferInstanceAs (ContinuousSMul ℝ (𝔫).toSubmodule)

private local instance [Module.Finite ℚ A] : T2Space B :=
  (AlgebraInvolution.coordinateEquiv ℝ (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space

private local instance [Module.Finite ℚ A] : FiniteDimensional ℝ (𝔫 : Type _) :=
  inferInstanceAs (Module.Finite ℝ (𝔫).toSubmodule)

private local instance [Module.Finite ℚ A] : LocallyCompactSpace (𝔫 : Type _) :=
  LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _

private local instance [Module.Finite ℚ A] : SecondCountableTopology (𝔫 : Type _) :=
  (Module.finBasis ℝ (𝔫 : Type _)).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology

private local instance : MeasurableSpace (𝔫 : Type _) := borel _
private local instance : BorelSpace (𝔫 : Type _) := ⟨rfl⟩
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

/-- Haar measure on the radical obtained from additive Haar measure by exponentiation. -/
def harrisRealUnipotentHaar : Measure N := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (addHaar : Measure (𝔫 : Type _)).map expN

local notation "μ" => harrisRealUnipotentHaar D C

private theorem continuous_unipotentBracket [Module.Finite ℚ A] :
    Continuous (fun x : 𝔫 × 𝔫 => ⁅x.1, x.2⁆) := by
  let : ContinuousMul B := ⟨IsModuleTopology.continuous_mul_of_finite ℝ B⟩
  have hcoe : Continuous (fun X : 𝔫 => (X.val : B)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h₁ : Continuous (fun x : 𝔫 × 𝔫 => (x.1.val : B)) := hcoe.comp continuous_fst
  have h₂ : Continuous (fun x : 𝔫 × 𝔫 => (x.2.val : B)) := hcoe.comp continuous_snd
  exact ((h₁.mul h₂).sub (h₂.mul h₁) |>.subtype_mk _ |>.subtype_mk _)

theorem isHaarMeasure_harrisRealUnipotentHaar : IsHaarMeasure μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let ν : Measure (𝔫 : Type _) := addHaar
  let e := expN
  have he : Measurable e := e.continuous.measurable
  change IsHaarMeasure (ν.map e)
  refine { toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
           lt_top_of_isCompact := ?_
           toIsMulLeftInvariant := ⟨?_⟩ }
  · intro K hK
    let : T2Space N := e.symm.isEmbedding.t2Space
    rw [Measure.map_apply he hK.measurableSet]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  · intro u
    obtain ⟨X, rfl⟩ := e.surjective u
    let q (Y : 𝔫) : Z :=
      ⟨(1 / 2 : ℝ) • ⁅X, Y⁆, (Z).smul_mem _ (harrisRealWittPositive_lie_mem_center D C X Y)⟩
    have hq : Measurable q :=
      ((continuous_unipotentBracket D C).comp (continuous_const.prodMk continuous_id)
        |>.const_smul (1 / 2 : ℝ) |>.subtype_mk _).measurable
    have hqadd (Y : 𝔫) (z : Z) : q (Y + (z : 𝔫)) = q Y := by
      apply Subtype.ext
      change (1 / 2 : ℝ) • ⁅X, Y + (z : 𝔫)⁆ = (1 / 2 : ℝ) • ⁅X, Y⁆
      have hz : ∀ U : 𝔫, ⁅U, (z : 𝔫)⁆ = 0 := z.property
      rw [lie_add, hz, add_zero]
    have hT : MeasurePreserving (fun Y : 𝔫 => X + (Y + (q Y : 𝔫))) ν ν :=
      (measurePreserving_add_left ν X).comp (measurePreserving_submoduleShear ν Z q hq hqadd)
    have hcomp : (e X * ·) ∘ e = e ∘ (fun Y : 𝔫 => X + (Y + (q Y : 𝔫))) := by
      funext Y
      change e X * e Y = e (X + (Y + (1 / 2 : ℝ) • ⁅X, Y⁆))
      rw [← add_assoc, harrisRealUnipotentExp_mul]
    have hme : Measurable (e X * ·) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hme he, hcomp,
      ← Measure.map_map he hT.measurable, hT.map_eq]

private theorem unipotentAd_lie (p : P) (X Y : 𝔫) :
    harrisRealUnipotentAd D C p ⁅X, Y⁆ =
      ⁅harrisRealUnipotentAd D C p X, harrisRealUnipotentAd D C p Y⁆ := by
  apply Subtype.ext
  apply Subtype.ext
  let u := p.val.val.1
  let x := (X.val : B)
  let y := (Y.val : B)
  change ((harrisRealUnipotentAd D C p ⁅X, Y⁆).val : B) =
    ((harrisRealUnipotentAd D C p X).val : B) * ((harrisRealUnipotentAd D C p Y).val : B) -
    ((harrisRealUnipotentAd D C p Y).val : B) * ((harrisRealUnipotentAd D C p X).val : B)
  simp only [harrisRealUnipotentAd_val]
  change (u : B) * (x * y - y * x) * ↑u⁻¹ =
    ((u : B) * x * ↑u⁻¹) * ((u : B) * y * ↑u⁻¹) -
    ((u : B) * y * ↑u⁻¹) * ((u : B) * x * ↑u⁻¹)
  have hcancel (z : B) : (↑u⁻¹ : B) * ((u : B) * z) = z := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  simp only [mul_sub, sub_mul, mul_assoc, hcancel]

private theorem unipotentAd_mem_center (p : P) {X : 𝔫} (hX : X ∈ Z) :
    harrisRealUnipotentAd D C p X ∈ Z := by
  change ∀ Y : 𝔫, ⁅Y, harrisRealUnipotentAd D C p X⁆ = 0
  intro Y
  obtain ⟨U, rfl⟩ := (harrisRealUnipotentAd D C p).surjective Y
  change ∀ U : 𝔫, ⁅U, X⁆ = 0 at hX
  rw [← unipotentAd_lie, hX, map_zero]

/-- The Lang map \(u\mapsto p^{-1}u^{-1}pu\) on the real unipotent radical. -/
def harrisRealUnipotentDisplacement (p : P) (u : N) : N :=
  harrisRealUnipotentConj D C p⁻¹ u⁻¹ * u

theorem continuous_harrisRealUnipotentDisplacement (p : P) :
    Continuous (harrisRealUnipotentDisplacement D C p) := by
  let : Module.Finite ℚ A := D.finite_rat
  have h : Continuous fun u : N => harrisRealUnipotentConj D C p⁻¹ u⁻¹ := by
    exact (((continuous_const.mul continuous_subtype_val.inv).mul_const _).subtype_mk _)
  exact h.mul continuous_id

/-- If the adjoint displacement has no kernel, the Lang map carries radical
Haar measure to a positive scalar multiple of itself. -/
theorem map_harrisRealUnipotentDisplacement (p : P)
    (hreg : Function.Injective (fun X : 𝔫 => X - harrisRealUnipotentAd D C p⁻¹ X)) :
    ∃ c : ℝ≥0, 0 < c ∧ (μ).map (harrisRealUnipotentDisplacement D C p) = c • μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let A₀ := harrisRealUnipotentAd D C p⁻¹
  let L := LinearEquiv.ofInjectiveEndo (LinearMap.id - A₀.toLinearMap) hreg
  let ν : Measure (𝔫 : Type _) := addHaar
  have hLc : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have hLZ (X : 𝔫) (hX : X ∈ Z) : L X ∈ Z :=
    (Z).sub_mem hX (unipotentAd_mem_center D C _ hX)
  let LZ := L.toLinearMap.restrict hLZ
  have hLZinj : Function.Injective LZ := by
    intro X Y h
    apply Subtype.ext
    apply L.injective
    exact congrArg (fun z : Z => (z : 𝔫)) h
  have hsymmZ (X : Z) : L.symm (X : 𝔫) ∈ Z := by
    obtain ⟨Y, hY⟩ := (LinearEquiv.ofInjectiveEndo LZ hLZinj).surjective X
    have h : L (Y : 𝔫) = (X : 𝔫) := congrArg Subtype.val hY
    rw [← h, L.symm_apply_apply]
    exact Y.property
  let q (X : 𝔫) : Z :=
    ⟨-(1 / 2 : ℝ) • ⁅A₀ (L.symm X), L.symm X⁆,
      (Z).smul_mem _ (harrisRealWittPositive_lie_mem_center D C _ _)⟩
  have hq : Measurable q := by
    have hL' := L.symm.toContinuousLinearEquiv.continuous
    have hA := A₀.toContinuousLinearEquiv.continuous
    exact ((continuous_unipotentBracket D C).comp ((hA.comp hL').prodMk hL')
      |>.const_smul (-(1 / 2 : ℝ)) |>.subtype_mk _).measurable
  have hqadd (X : 𝔫) (Y : Z) : q (X + (Y : 𝔫)) = q X := by
    have hY₁ : ∀ U : 𝔫, ⁅U, L.symm (Y : 𝔫)⁆ = 0 := hsymmZ Y
    have hY₂ : ∀ U : 𝔫, ⁅U, A₀ (L.symm (Y : 𝔫))⁆ = 0 :=
      unipotentAd_mem_center D C _ (hsymmZ Y)
    have hY₃ (U : 𝔫) : ⁅A₀ (L.symm (Y : 𝔫)), U⁆ = 0 := by
      rw [← neg_zero, ← hY₂ U, lie_skew]
    apply Subtype.ext
    change -(1 / 2 : ℝ) • ⁅A₀ (L.symm (X + (Y : 𝔫))), L.symm (X + (Y : 𝔫))⁆ =
      -(1 / 2 : ℝ) • ⁅A₀ (L.symm X), L.symm X⁆
    simp only [map_add, lie_add, add_lie, hY₁, hY₃, add_zero]
  let S : 𝔫 → 𝔫 := fun X => X + (q X : 𝔫)
  have hS : MeasurePreserving S ν ν := measurePreserving_submoduleShear ν Z q hq hqadd
  let T := harrisRealUnipotentDisplacement D C p
  have hT : Measurable T := (continuous_harrisRealUnipotentDisplacement D C p).measurable
  have hexp : Measurable expN := (expN).continuous.measurable
  have hcomp : T ∘ expN = expN ∘ (S ∘ L) := by
    funext X
    change T (expN X) = expN (L X + -(1 / 2 : ℝ) • ⁅A₀ (L.symm (L X)), L.symm (L X)⁆)
    rw [L.symm_apply_apply]
    change T (expN X) = expN (X - A₀ X + -(1 / 2 : ℝ) • ⁅A₀ X, X⁆)
    rw [neg_smul, ← sub_eq_add_neg, harrisRealUnipotentExp_displacement]
    rfl
  have : IsAddHaarMeasure (ν.map L) := L.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  let c := addHaarScalarFactor (ν.map L) ν
  refine ⟨c, addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  change (ν.map expN).map T = c • ν.map expN
  rw [Measure.map_map hT hexp, hcomp, ← Measure.map_map hexp (hS.measurable.comp hLc),
    ← Measure.map_map hS.measurable hLc, isAddLeftInvariant_eq_smul (ν.map L) ν,
    Measure.map_smul _ hS.measurable.aemeasurable, hS.map_eq, Measure.map_smul _ hexp.aemeasurable]

end Langlands.Shimura.KottwitzReal
