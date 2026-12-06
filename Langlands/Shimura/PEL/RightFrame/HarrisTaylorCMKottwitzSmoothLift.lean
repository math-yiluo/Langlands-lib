import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzNormOne
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.Unitary.SimilitudeAdelicLieAlgebra
import Langlands.Global.AdelicDixmierMalliavin
import Langlands.JacquetLanglands.HarrisAwaySplitting

/-! # Smooth adelic lifts of the test on the Harris quotient -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField Set Topology
open scoped Classical TensorProduct ContDiff Manifold CategoryTheory.MonObj CompactlySupported

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.JacquetLanglands

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "G" => D.rationalGroupScheme
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option hygiene false in
local notation "H" => KottwitzGlobal.QuotientPoints D.rationalInvolution
local notation "P" => (positiveRealScalars : Type)

/-- The adelic group splits as the positive real scalars and the Harris quotient group. -/
def kottwitzSplitCoordinates : AdelicGroupPoints ℚ G ≃ₜ* P × H := by
  have := D.finite_rat
  let assoc : ((P × normOne σ) × Gf) ≃ₜ* P × normOne σ × Gf :=
    { (MulEquiv.prodAssoc : ((P × normOne σ) × Gf) ≃* P × normOne σ × Gf) with
      continuous_toFun := (Homeomorph.prodAssoc P (normOne σ) Gf).continuous
      continuous_invFun := (Homeomorph.prodAssoc P (normOne σ) Gf).symm.continuous }
  exact D.adelicPointsContinuousEquiv.trans
    ((continuousMulEquivProdCongr (splitCentreContinuousEquiv σ).symm
      (ContinuousMulEquiv.refl Gf)).trans assoc)

@[simp] theorem kottwitzSplitCoordinates_fst_val (g : AdelicGroupPoints ℚ G) :
    (D.kottwitzSplitCoordinates g).1.val = scale σ (D.adelicPointsContinuousEquiv g).1 := rfl

@[simp] theorem kottwitzSplitCoordinates_snd (g : AdelicGroupPoints ℚ G) :
    (D.kottwitzSplitCoordinates g).2 = D.kottwitzQuotientProjection g := rfl

/-- A radial cutoff times the real test on the normalized real point and a finite test. -/
def kottwitzAdelicLift {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ}
    (b : ℝ → ℂ) (f : TestFunction σ χ) (v : Gf → ℂ) (g : AdelicGroupPoints ℚ G) : ℂ :=
  let p := D.adelicPointsContinuousEquiv g
  b (scale σ p.1 : ℝ) * (f.toFun (normalized σ p.1).val * v p.2)

@[simp] theorem kottwitzAdelicLift_split {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ}
    (b : ℝ → ℂ) (f : TestFunction σ χ) (v : Gf → ℂ) (p : P × H) :
    D.kottwitzAdelicLift b f v (D.kottwitzSplitCoordinates.symm p) =
      b (p.1.val : ℝ) * (f.toFun p.2.1.val * v p.2.2) := by
  have eq := D.kottwitzSplitCoordinates.apply_symm_apply p
  have h₁ := congrArg (fun z : P × H => z.1.val) eq
  have h₂ := congrArg Prod.snd eq
  rw [kottwitzSplitCoordinates_fst_val] at h₁
  rw [kottwitzSplitCoordinates_snd] at h₂
  simp only [kottwitzAdelicLift, h₁, ← h₂, kottwitzQuotientProjection_apply]

omit [IsScalarTower ℚ K A] in
private theorem normalized_realElement (g : (σ).Points ℝ) :
    (normalized σ g).val.realElement = (scale σ g : ℝ)⁻¹ • g.realElement := by
  change ((scalarPoint σ (scale σ g))⁻¹ * g).realElement = _
  rw [← map_inv, AlgebraInvolution.Points.realElement_mul]
  change algebraMap ℝ (ℝ ⊗[ℚ] A) (((scale σ g)⁻¹ : ℝˣ) : ℝ) * g.realElement = _
  rw [← Algebra.smul_def, Units.val_inv_eq_inv_val]

private theorem contMDiff_kottwitzRealLift {d : ℕ}
    (hs : SmoothOfRelativeDimension d (G).X.hom)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (f : TestFunction σ χ)
    {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hs
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℂ) ∞
      (fun x => b (scale σ (D.infiniteAdelicPointsContinuousEquiv x) : ℝ) *
        f.toFun (normalized σ (D.infiniteAdelicPointsContinuousEquiv x)).val) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hs
  let I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
  let e := D.infiniteAdelicPointsContinuousEquiv
  let c := (Algebra.TensorProduct.basis ℝ D.rationalBasis).equivFun
  let ν (x : InfiniteAdelicGroupPoints ℚ G) : ℝ := multiplier σ (e x)
  let r (x : InfiniteAdelicGroupPoints ℚ G) : ℝ := scale σ (e x)
  have hν : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν := D.contMDiff_similitudeValues hs .multiplier
  have hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r := by
    intro x
    have hx : ν x ≠ 0 := (multiplier σ (e x)).ne_zero
    have habs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => |ν y|) x :=
      (contDiffAt_abs hx).comp_contMDiffAt (hν x)
    have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (|ν x|) := Real.contDiffAt_sqrt (abs_ne_zero.mpr hx)
    exact hsqrt.comp_contMDiffAt
      (f := fun y : InfiniteAdelicGroupPoints ℚ G => |ν y|) (x := x) habs
  have hc : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞
      (fun x => c (e x).realElement) :=
    contMDiff_pi_module_iff.mpr fun i => D.contMDiff_similitudeValues hs (.unit i)
  let u (x : InfiniteAdelicGroupPoints ℚ G) := c (normalized σ (e x)).val.realElement
  have hu : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞ u := by
    have he : u = fun x => (r x)⁻¹ • c (e x).realElement := by
      funext x
      simp only [u, r, normalized_realElement, map_smul]
    rw [he]
    exact (fun x => ((hr x).inv₀ (scale σ (e x)).ne_zero).smul (hc x))
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => f.toFun (normalized σ (e x)).val) := by
    intro x
    obtain ⟨Ω, F, hΩ, h₀, hF, he⟩ := f.smooth _ c (normalized σ (e x)).val
    have hmem : ∀ᶠ y in 𝓝 x, u y ∈ Ω :=
      hu.continuous.continuousAt.eventually_mem (hΩ.mem_nhds h₀)
    have hF' : ContDiffAt ℝ ∞ F (u x) := hF.contDiffAt (hΩ.mem_nhds h₀)
    exact (hF'.comp_contMDiffAt (f := u) (x := x) (hu x)).congr_of_eventuallyEq
      (hmem.mono fun y hy => he _ hy)
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((hb.contMDiff.comp hr).prodMk_space hf)

/-- For a group scheme smooth of relative dimension `d`, a smooth radial cutoff with compact
support on the positive scalars gives an adelic test whenever the finite factor is compactly
supported and invariant under open levels on both sides. -/
theorem isAdelicTestFunction_kottwitzAdelicLift {d : ℕ}
    (hs : SmoothOfRelativeDimension d (G).X.hom)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (f : TestFunction σ χ)
    {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (hbC : HasCompactSupport (fun r : P => b (r.val : ℝ)))
    (v : C_c(Gf, ℂ)) (L R : OpenSubgroup Gf)
    (hL : ∀ l ∈ L, ∀ g, v (l * g) = v g) (hR : ∀ l ∈ R, ∀ g, v (g * l) = v g) :
    IsAdelicTestFunction ℚ G (D.kottwitzAdelicLift b f v) := by
  have := D.finite_rat
  let ψ := D.kottwitzAdelicLift b f v
  let e := D.adelicPointsContinuousEquiv
  let e_f := D.finiteAdelicPointsContinuousEquiv
  let L' := L.comap e_f.toMonoidHom e_f.continuous
  let R' := R.comap e_f.toMonoidHom e_f.continuous
  let q := D.kottwitzSplitCoordinates
  have hψ : ψ = (fun p : P × H => b (p.1.val : ℝ) * (f.toFun p.2.1.val * v p.2.2)) ∘ q := by
    funext g
    simpa only [ψ, q, Function.comp_apply, ContinuousMulEquiv.symm_apply_apply] using
      D.kottwitzAdelicLift_split b f v (q g)
  have hψC : HasCompactSupport ψ := by
    rw [hψ]
    refine HasCompactSupport.comp_homeomorph ?_ q.toHomeomorph
    refine HasCompactSupport.of_support_subset_isCompact
      (hbC.prod (f.compact.prod v.hasCompactSupport)) ?_
    intro p hp
    exact ⟨subset_tsupport _ (fun h => hp (by simp [h])),
      subset_tsupport _ (fun h => hp (by simp [h])),
      subset_tsupport _ (fun h => hp (by simp [h]))⟩
  refine ⟨⟨?_, ?_, R', R'.isOpen, ?_⟩, hψC, L', L'.isOpen, ?_⟩
  · change Continuous ψ
    rw [hψ]
    exact ((hb.continuous.comp (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_fst))).mul
        (((continuous_of_isSmoothReal σ f.smooth).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
          (v.continuous.comp (continuous_snd.comp continuous_snd)))).comp q.continuous
  · intro l
    let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hs
    apply (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff ℚ G hs _).mpr
    change ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℂ) ∞
      (functionInfiniteSlice ℚ G ψ l)
    have he : functionInfiniteSlice ℚ G ψ l = (fun z : ℂ => z * v (e_f l)) ∘ (fun x =>
        (b (scale σ (D.infiniteAdelicPointsContinuousEquiv x) : ℝ) *
          f.toFun (normalized σ (D.infiniteAdelicPointsContinuousEquiv x)).val)) := by
      funext x
      simp only [functionInfiniteSlice, ψ, kottwitzAdelicLift,
        D.adelicPointsContinuousEquiv_pair, Function.comp_apply, mul_assoc, e_f]
    rw [he]
    exact (contDiff_id.mul contDiff_const).contMDiff.comp (D.contMDiff_kottwitzRealLift hs f hb)
  · intro l hl g
    change D.kottwitzAdelicLift b f v (g * AdelicGroupPoints.ofFinite ℚ G l) = ψ g
    have hmul : e (g * AdelicGroupPoints.ofFinite ℚ G l) = ((e g).1, (e g).2 * e_f l) := by
      rw [_root_.map_mul, D.adelicPointsContinuousEquiv_ofFinite]
      exact Prod.ext (mul_one _) rfl
    simp only [ψ, kottwitzAdelicLift, e] at hmul ⊢
    change e_f l ∈ R at hl
    rw [hmul]
    simp only [hR (e_f l) hl]
  · intro l hl g
    change D.kottwitzAdelicLift b f v (AdelicGroupPoints.ofFinite ℚ G l * g) = ψ g
    have hmul : e (AdelicGroupPoints.ofFinite ℚ G l * g) = ((e g).1, e_f l * (e g).2) := by
      rw [_root_.map_mul, D.adelicPointsContinuousEquiv_ofFinite]
      exact Prod.ext (one_mul _) rfl
    simp only [ψ, kottwitzAdelicLift, e] at hmul ⊢
    change e_f l ∈ L at hl
    rw [hmul]
    simp only [hL (e_f l) hl]

end Langlands.Shimura.CentralSimpleUnitaryData
