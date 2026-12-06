import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Hilbert space normalization of inverse discrete-series coefficients -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean

section CoefficientMap

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group J] [MeasurableSpace J] [MeasurableMul J]
    (μ : Measure J) [IsMulLeftInvariant μ] (π : J →* (H →L[ℂ] H))

local notation "L₂" => Lp ℂ 2 μ
local notation "V" => WithLp 2 (H × L₂)

private def coefficientGraph (v : H) : Submodule ℂ V where
  carrier := {z | (z.snd : J → ℂ) =ᵐ[μ] fun g => ⟪π g v, z.fst⟫_ℂ}
  zero_mem' :=
    (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).trans
      (EventuallyEq.of_eq (by ext g; simp))
  add_mem' {x y} hx hy :=
    (Lp.coeFn_add x.snd y.snd).trans (by
      filter_upwards [hx, hy] with g hxg hyg
      simp only [Pi.add_apply, WithLp.add_fst, inner_add_right, hxg, hyg])
  smul_mem' a x hx :=
    (Lp.coeFn_smul a x.snd).trans (by
      filter_upwards [hx] with g hxg
      simp only [Pi.smul_apply, WithLp.smul_fst, inner_smul_right, smul_eq_mul, hxg])

omit [CompleteSpace H] [MeasurableMul J] [IsMulLeftInvariant μ] in
private theorem isClosed_coefficientGraph (v : H) :
    IsClosed (coefficientGraph μ π v : Set V) := by
  refine IsSeqClosed.isClosed fun {z w} hmem hw => ?_
  have hs : Tendsto (fun n => (z n).snd) atTop (𝓝 w.snd) :=
    (WithLp.continuous_snd 2 H L₂).continuousAt.tendsto.comp hw
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have hx : ∀ᵐ g ∂μ, ∀ n : ℕ, (z n).snd g = ⟪π g v, (z n).fst⟫_ℂ :=
    ae_all_iff.2 hmem
  filter_upwards [hx, hlim] with g hg hlim'
  have hf : Continuous (fun x : V => ⟪π g v, x.fst⟫_ℂ) :=
    continuous_const.inner (WithLp.continuous_fst 2 H L₂)
  have h := (hf.continuousAt.tendsto.comp hw).comp hk.tendsto_atTop
  exact tendsto_nhds_unique (hlim'.congr (fun n => hg (k n))) h

omit [CompleteSpace H] [MeasurableSpace J] [MeasurableMul J] in
private theorem action_inv (g : J) (x : H) : π g (π g⁻¹ x) = x := by
  change (π g * π g⁻¹) x = x
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

set_option maxHeartbeats 600000 in
private theorem exists_coefficient_map
    (hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) (v : H) (hv : v ≠ 0)
    (hL : MemLp (fun g => ⟪π g v, v⟫_ℂ) 2 μ) :
    ∃ T : H →L[ℂ] L₂,
      (∀ x, (T x : J → ℂ) =ᵐ[μ] fun g => ⟪π g v, x⟫_ℂ) ∧
      ∀ g x, T (π g x) = Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹) (T x) := by
  let W := coefficientGraph μ π v
  let _ : CompleteSpace W := (isClosed_coefficientGraph μ π v).isComplete.completeSpace_coe
  let p := (WithLp.fstL 2 ℂ H L₂).comp W.subtypeL
  let q := (WithLp.sndL 2 ℂ H L₂).comp W.subtypeL
  have hinj : Function.Injective p := by
    apply (LinearMap.ker_eq_bot (f := p.toLinearMap)).mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    change p z = 0 at hz
    have hq : q z = 0 := by
      apply Lp.ext
      have h := z.property
      change (q z : J → ℂ) =ᵐ[μ] fun g => ⟪π g v, p z⟫_ℂ at h
      simp only [hz, inner_zero_right] at h
      exact h.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm
    apply Subtype.ext
    exact (WithLp.equiv 2 (H × L₂)).injective (Prod.ext hz hq)
  have hp : p ≠ 0 := by
    let z : W := ⟨WithLp.toLp 2 (v, hL.toLp _), hL.coeFn_toLp⟩
    intro he
    exact hv (congrArg (fun S : W →L[ℂ] H => S z) he)
  let L (g : J) : L₂ →ₗᵢ[ℂ] L₂ :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)
  let act (g : J) (z : W) : W := by
    refine ⟨WithLp.toLp 2 (π g (p z), L g (q z)), ?_⟩
    have hz : (q z : J → ℂ) =ᵐ[μ] fun x => ⟪π x v, p z⟫_ℂ := z.property
    have hg := hz.comp_tendsto (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.tendsto_ae
    change (L g (q z) : J → ℂ) =ᵐ[μ] fun x => ⟪π x v, π g (p z)⟫_ℂ
    refine (Lp.coeFn_compMeasurePreserving (q z) (measurePreserving_mul_left μ g⁻¹)).trans
      (hg.trans (EventuallyEq.of_eq ?_))
    funext x
    change ⟪π (g⁻¹ * x) v, p z⟫_ℂ = _
    rw [← hunit g]
    congr 1
    change (π g * π (g⁻¹ * x)) v = π x v
    rw [← map_mul, mul_inv_cancel_left]
  have hpAct (g : J) (z : W) : p (act g z) = π g (p z) := rfl
  have hqAct (g : J) (z : W) : q (act g z) = L g (q z) := rfl
  have hinner (g : J) (z w : W) :
      ⟪act g z, act g w⟫_ℂ = ⟪z, w⟫_ℂ := by
    change ⟪π g (p z), π g (p w)⟫_ℂ + ⟪L g (q z), L g (q w)⟫_ℂ =
      ⟪p z, p w⟫_ℂ + ⟪q z, q w⟫_ℂ
    rw [hunit, LinearIsometry.inner_map_map]
  have hAdj (g : J) (x : H) : p.adjoint (π g x) = act g (p.adjoint x) := by
    apply ext_inner_right ℂ
    intro z
    calc
      ⟪p.adjoint (π g x), z⟫_ℂ = ⟪x, p (act g⁻¹ z)⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, hpAct, ← hunit g x, action_inv]
      _ = ⟪act g (p.adjoint x), z⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← hinner g]
        congr 1
        exact hinj (by rw [hpAct, hpAct, action_inv])
  have hcomm (g : J) : Commute (p.comp p.adjoint) (π g) := by
    apply ContinuousLinearMap.ext
    intro x
    change p (p.adjoint (π g x)) = π g (p (p.adjoint x))
    rw [hAdj, hpAct]
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute π hunit hirr _ hcomm
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_smul] at hc
    have hzero : p.adjoint.adjoint.comp p.adjoint = 0 := by
      rw [ContinuousLinearMap.adjoint_adjoint, hc]
    have hpstar := ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hzero
    apply hp
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro x
    change ⟪x, p z⟫_ℂ = ⟪x, (0 : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left p z x, hpstar]
    simp
  let r := c⁻¹ • p.adjoint
  have hpr (x : H) : p (r x) = x := by
    have he : p (p.adjoint x) = c • x := congrArg (fun S : H →L[ℂ] H => S x) hc
    change p (c⁻¹ • p.adjoint x) = x
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨q.comp r, fun x => ?_, fun g x => ?_⟩
  · have h := (r x).property
    change (q (r x) : J → ℂ) =ᵐ[μ] fun g => ⟪π g v, p (r x)⟫_ℂ at h
    simpa only [ContinuousLinearMap.comp_apply, hpr] using h
  · change q (r (π g x)) = q (act g (r x))
    exact congrArg q (hinj (calc
      p (r (π g x)) = π g x := hpr _
      _ = π g (p (r x)) := congrArg (π g) (hpr x).symm
      _ = p (act g (r x)) := (hpAct g (r x)).symm))

end CoefficientMap

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- A unit finite vector in an essentially discrete series has a positive
normalization for the Hilbert space pairing of its inverse coefficients. -/
def HarrisNormOneInverseCoefficientNormalizationStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    ∃ (v : P.finitePart.toSubmodule) (d : ℝ), ‖(v : P.Space)‖ = 1 ∧ 0 < d ∧
      let a := fun (x : P.Space) (g : G₁) => ⟪(v : P.Space), P.action g.val⁻¹ x⟫_ℂ
      (∀ x, MemLp (a x) 2 μ) ∧
      ∀ x y, Integrable (fun g => ⟪a x g, a y g⟫_ℂ) μ ∧
        (d : ℂ) * (∫ g, ⟪a x g, a y g⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ

/-- The Hilbert pairing of inverse coefficients can be normalized using any prescribed
unit vector in the compact-finite part. -/
def HarrisNormOneUnitVectorCoefficientNormalizationStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    ∀ e : P.finitePart.toSubmodule, ‖(e : P.Space)‖ = 1 →
      ∃ d : ℝ, 0 < d ∧
        let a := fun (x : P.Space) (g : G₁) => ⟪(e : P.Space), P.action g.val⁻¹ x⟫_ℂ
        (∀ x, MemLp (a x) 2 μ) ∧
        ∀ x y, Integrable (fun g => ⟪a x g, a y g⟫_ℂ) μ ∧
          (d : ℂ) * (∫ g, ⟪a x g, a y g⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ

set_option maxHeartbeats 1500000 in
theorem harrisNormOneUnitVectorCoefficientNormalization :
    HarrisNormOneUnitVectorCoefficientNormalizationStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hds hχ e he
  let _ := hμ
  let _ : Module.Finite ℚ A := D.finite_rat
  have he0 : (e : P.Space) ≠ 0 := by
    intro hz
    simp [hz] at he
  let π := P.action.comp (normOne σ).subtype
  have hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := hds.1
  have hirr : IsTopologicallyIrreducible π := P.isTopologicallyIrreducible_normOne hχ
  have hcont (x : P.Space) : Continuous (fun g : G₁ => ⟪π g (e : P.Space), x⟫_ℂ) :=
    (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)).inner continuous_const
  have hL : MemLp (fun g : G₁ => ⟪π g (e : P.Space), (e : P.Space)⟫_ℂ) 2 μ := by
    refine (hds.2 e e).congr_norm (hcont _).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    exact norm_inner_symm _ _
  obtain ⟨T, hT, htrans⟩ := exists_coefficient_map μ π hunit hirr e he0 hL
  have hcomm (g : G₁) : Commute (T.adjoint.comp T) (π g) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    calc
      ⟪(T.adjoint.comp T) (π g x), y⟫_ℂ =
          ⟪T (π g x), T (π g (π g⁻¹ y))⟫_ℂ := by rw [action_inv, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪T x, T (π g⁻¹ y)⟫_ℂ := by
        rw [htrans g, htrans g]
        let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
          Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)
        exact L.inner_map_map _ _
      _ = ⟪(π g * T.adjoint.comp T) x, y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← hunit g, action_inv]
        rfl
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute π hunit hirr _ hcomm
  have hinner (x y : P.Space) : ⟪T x, T y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    have h : T.adjoint (T y) = c • y := congrArg (fun S : P.Space →L[ℂ] P.Space => S y) hc
    rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_smul_right]
  have hTe : T (e : P.Space) ≠ 0 := by
    intro hz
    have hae := hT (e : P.Space)
    rw [hz] at hae
    have eq := Measure.eq_of_ae_eq
      ((Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm.trans hae)
      (continuous_const (y := (0 : ℂ))) (hcont (e : P.Space))
    have hh := congrFun eq (1 : G₁)
    simp [map_one, he, inner_self_eq_norm_sq_to_K] at hh
  have hcReal : c = (↑(‖T (e : P.Space)‖ ^ 2) : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K, he] using (hinner (e : P.Space) (e : P.Space)).symm
  let d : ℝ := (‖T (e : P.Space)‖ ^ 2)⁻¹
  have hd : 0 < d := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hTe) 2)
  have hdc : (d : ℂ) * c = 1 := by
    rw [hcReal]
    norm_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hTe))
  refine ⟨d, hd, ?_⟩
  have ha (x : P.Space) :
      (T x : G₁ → ℂ) =ᵐ[μ] fun g => ⟪(e : P.Space), P.action g.val⁻¹ x⟫_ℂ := by
    refine (hT x).trans (EventuallyEq.of_eq (funext fun g => ?_))
    change ⟪π g (e : P.Space), x⟫_ℂ = ⟪(e : P.Space), π g⁻¹ x⟫_ℂ
    rw [← hunit g (e : P.Space) (π g⁻¹ x), action_inv]
  refine ⟨fun x => (memLp_congr_ae (ha x)).mp (Lp.memLp (T x)), fun x y => ?_⟩
  have hae : (fun g => ⟪T x g, T y g⟫_ℂ) =ᵐ[μ]
      fun g : G₁ => ⟪⟪(e : P.Space), P.action g.val⁻¹ x⟫_ℂ,
        ⟪(e : P.Space), P.action g.val⁻¹ y⟫_ℂ⟫_ℂ := by
    filter_upwards [ha x, ha y] with g hx hy
    rw [hx, hy]
  refine ⟨(integrable_congr hae).mp (L2.integrable_inner (T x) (T y)), ?_⟩
  rw [← integral_congr_ae hae, ← L2.inner_def, hinner x y, ← mul_assoc, hdc, one_mul]

theorem harrisNormOneInverseCoefficientNormalization :
    HarrisNormOneInverseCoefficientNormalizationStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hds hχ
  let _ : Nontrivial P.finitePart.toSubmodule :=
    RealRepresentation.nontrivial_finitePart D C P hds.1 _ hχ
  obtain ⟨v, hv⟩ := exists_ne (0 : P.finitePart.toSubmodule)
  let e : P.finitePart.toSubmodule := (‖v‖⁻¹ : ℝ) • v
  have he : ‖(e : P.Space)‖ = 1 := by
    change ‖(‖v‖⁻¹ : ℝ) • (v : P.Space)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  obtain ⟨d, hd, hp⟩ := harrisNormOneUnitVectorCoefficientNormalization D C χ μ hμ P hds hχ e he
  exact ⟨e, d, he, hd, hp⟩

/-- The inverse coefficients at a fixed compact-finite vector of a discrete series
define a bounded coefficient map into `L²` intertwining left translation. -/
theorem RealRepresentation.exists_normOneInverseCoefficientMap
    (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ)
    (hds : P.IsDiscreteSeries μ) (e : P.finitePart.toSubmodule) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∃ T : P.Space →L[ℂ] Lp ℂ 2 μ,
      (∀ x, (T x : G₁ → ℂ) =ᵐ[μ] fun g => ⟪(e : P.Space), P.action g.val⁻¹ x⟫_ℂ) ∧
      ∀ (g : G₁) x, T (P.action g.val x) =
        Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹) (T x) := by
  let _ : Module.Finite ℚ A := D.finite_rat
  by_cases he : (e : P.Space) = 0
  · refine ⟨0, fun x => ?_, fun g x => ?_⟩
    · have hzero := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)
      exact hzero.trans (Eventually.of_forall fun g => by
        change 0 = ⟪(e : P.Space), P.action g.val⁻¹ x⟫_ℂ
        rw [he, inner_zero_left])
    · exact (map_zero (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹))).symm
  let π := P.action.comp (normOne σ).subtype
  have hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := hds.1
  have hcont : Continuous fun g : G₁ => ⟪π g (e : P.Space), (e : P.Space)⟫_ℂ :=
    (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)).inner continuous_const
  have hL : MemLp (fun g : G₁ => ⟪π g (e : P.Space), (e : P.Space)⟫_ℂ) 2 μ :=
    (hds.2 e e).congr_norm hcont.aestronglyMeasurable (Eventually.of_forall fun _ => norm_inner_symm _ _)
  obtain ⟨T, hT, htrans⟩ :=
    exists_coefficient_map μ π hunit (P.isTopologicallyIrreducible_normOne hχ) e he hL
  refine ⟨T, fun x => (hT x).mono fun g hg => ?_, htrans⟩
  rw [hg]
  change ⟪π g (e : P.Space), x⟫_ℂ = ⟪(e : P.Space), π g⁻¹ x⟫_ℂ
  rw [← hunit g (e : P.Space) (π g⁻¹ x), action_inv]

end Langlands.Shimura.KottwitzReal
