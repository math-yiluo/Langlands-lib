import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Periodization of smooth functions on the norm-one Harris group -/

noncomputable section

open Function Set
open scoped ContDiff Manifold Matrix.Norms.Operator Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
local notation "IU" => 𝓘(ℝ, 𝔤₀)

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ

/-- A function on the left quotient is smooth exactly when its pullback to the norm-one group
is smooth for the exponential charts. -/
theorem mem_harrisUnitarySmoothQuotient_iff (F : LeftQuotient Δ → ℂ) :
    F ∈ harrisUnitarySmoothQuotient n I d Δ ↔
      (letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun g : G¹ => F (q g))) := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  constructor
  · intro hF
    exact contMDiff_harrisUnitarySmoothQuotient_pullback Δ ⟨F, hF⟩
  · intro hF x
    have hm : ContMDiff IU IU ∞ (fun Y : 𝔤₀ => h.expG Y * x) :=
      h.contMDiff_expG.mul contMDiff_const
    exact ((hF.comp hm).contDiff).contDiffAt

theorem harrisUnitarySmoothQuotient_mul_mem {F₁ F₂ : LeftQuotient Δ → ℂ} (h₁ : F₁ ∈ S∞)
    (h₂ : F₂ ∈ S∞) : F₁ * F₂ ∈ S∞ :=
  fun x => (h₁ x).mul (h₂ x)

theorem harrisUnitarySmoothQuotient_const_mem (c : ℂ) :
    (fun _ : LeftQuotient Δ => c) ∈ S∞ :=
  fun _ => contDiffAt_const

theorem harrisUnitarySmoothQuotient_star_mem {F : LeftQuotient Δ → ℂ} (hF : F ∈ S∞) :
    star F ∈ S∞ := by
  intro x
  have hx : ContDiffAt ℝ ∞ (fun Y => F (q (harrisUnitaryExp n I d Y * x))) 0 := hF x
  exact Complex.conjCLE.contDiff.contDiffAt.comp 0 hx

/-- Smooth bump functions on the norm-one group: for every neighbourhood `s` of `x` there is a
smooth compactly supported `b ≥ 0` with `b x = 1` and closed support in `s`. -/
theorem exists_harrisUnitaryBump (x : G¹) {s : Set G¹} (hs : s ∈ 𝓝 x) :
    ∃ b : G¹ → ℝ, (letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℝ) ∞ b) ∧
      HasCompactSupport b ∧ tsupport b ⊆ s ∧ (∀ g, 0 ≤ b g) ∧ b x = 1 := by
  let h := hU
  let _ := h.chartedSpace
  have := h.isManifold ∞
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IU) x).mem_iff.1 hs
  exact ⟨f, f.contMDiff, f.hasCompactSupport, hf, fun _ => f.nonneg, f.eq_one⟩

/-- The left translates by `Δ` of a compactly supported function on the norm-one group have
locally finite supports. -/
theorem locallyFinite_harrisUnitaryTranslates [DiscreteTopology Δ] {E : Type*} [Zero E]
    {f : G¹ → E} (hf : HasCompactSupport f) :
    LocallyFinite fun γ : Δ => support fun g => f (γ.val * g) := by
  have := (hU).locallyCompactSpace
  intro x
  obtain ⟨U, hUc, hUx⟩ := exists_compact_mem_nhds x
  refine ⟨U, hUx, ?_⟩
  have hK : IsCompact (tsupport f * U⁻¹) := hf.isCompact.mul hUc.inv
  have hfin : (Subtype.val ⁻¹' (tsupport f * U⁻¹) : Set Δ).Finite :=
    ((Subgroup.isClosed_of_discreteTopology (U := Δ)).isClosedEmbedding_subtypeVal.isCompact_preimage
      hK).finite_of_discrete
  refine hfin.subset ?_
  rintro γ ⟨g, hg, hgU⟩
  exact ⟨γ.val * g, subset_tsupport _ hg, g⁻¹, Set.inv_mem_inv.2 hgU, mul_inv_cancel_right _ _⟩

/-- The sum over `Δ` of the left translates of a function on the norm-one group. -/
def harrisUnitaryTranslateSum {E : Type*} [AddCommMonoid E] (f : G¹ → E) (g : G¹) : E :=
  ∑ᶠ γ : Δ, f (γ.val * g)

omit [Fintype I] in
theorem harrisUnitaryTranslateSum_mul {E : Type*} [AddCommMonoid E] (f : G¹ → E) (γ : Δ)
    (g : G¹) : harrisUnitaryTranslateSum Δ f (γ.val * g) = harrisUnitaryTranslateSum Δ f g := by
  unfold harrisUnitaryTranslateSum
  have := finsum_comp_equiv (Equiv.mulRight γ) (f := fun δ : Δ => f (δ.val * g))
  simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc] using this

/-- **Periodization**: the function `Δ g ↦ ∑ᶠ γ ∈ Δ, f (γ g)` on the left quotient, a `finsum`
(zero when infinitely many terms are nonzero). For discrete `Δ` and compactly supported `f`,
only finitely many terms are nonzero at each `g` (`hasFiniteSupport_harrisUnitaryTranslates`). -/
def harrisUnitaryPeriodization {E : Type*} [AddCommMonoid E] (f : G¹ → E) :
    LeftQuotient Δ → E :=
  descend Δ (harrisUnitaryTranslateSum Δ f) (harrisUnitaryTranslateSum_mul Δ f)

omit [Fintype I] in
@[simp]
theorem harrisUnitaryPeriodization_mk {E : Type*} [AddCommMonoid E] (f : G¹ → E) (g : G¹) :
    harrisUnitaryPeriodization Δ f (q g) = ∑ᶠ γ : Δ, f (γ.val * g) :=
  rfl

/-- The sum of the translates of a smooth compactly supported function is smooth. -/
theorem contMDiff_harrisUnitaryTranslateSum [DiscreteTopology Δ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G¹ → E}
    (hf : letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, E) ∞ f) (hfc : HasCompactSupport f) :
    letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, E) ∞ (harrisUnitaryTranslateSum Δ f) := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  exact contMDiff_finsum (fun γ => hf.comp (contMDiff_const.mul contMDiff_id))
    (locallyFinite_harrisUnitaryTranslates Δ hfc)

/-- The periodization of a smooth compactly supported function is a smooth function on the
quotient. -/
theorem harrisUnitaryPeriodization_mem [DiscreteTopology Δ] {f : G¹ → ℂ}
    (hf : letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) :
    harrisUnitaryPeriodization Δ f ∈ S∞ :=
  (mem_harrisUnitarySmoothQuotient_iff Δ _).2 (contMDiff_harrisUnitaryTranslateSum Δ hf hfc)

/-- Only finitely many translates of a compactly supported function are nonzero at a point. -/
theorem hasFiniteSupport_harrisUnitaryTranslates [DiscreteTopology Δ] {E : Type*} [Zero E]
    {f : G¹ → E} (hf : HasCompactSupport f) (g : G¹) :
    (support fun γ : Δ => f (γ.val * g)).Finite :=
  (locallyFinite_harrisUnitaryTranslates Δ hf).point_finite g

/-- Smooth functions separate the points of the quotient by a discrete subgroup. -/
theorem exists_harrisUnitarySmoothQuotient_ne [DiscreteTopology Δ] {q₁ q₂ : LeftQuotient Δ}
    (hne : q₁ ≠ q₂) : ∃ F ∈ S∞, F q₁ ≠ F q₂ := by
  have := leftQuotient_t2Space Δ (Subgroup.isClosed_of_discreteTopology (U := Δ))
  let _ := (hU).chartedSpace
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  have hs : (q ⁻¹' {q₂})ᶜ ∈ 𝓝 x :=
    ((isClosed_singleton.preimage
      (leftQuotient_isOpenQuotientMap Δ).continuous).isOpen_compl).mem_nhds hne
  obtain ⟨b, hb, hbc, hbs, hb0, hbx⟩ := exists_harrisUnitaryBump x hs
  let f : G¹ → ℂ := fun g => (b g : ℂ)
  have hf : letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ f :=
    Complex.ofRealCLM.contMDiff.comp hb
  have hfc : HasCompactSupport f := hbc.comp_left Complex.ofReal_zero
  refine ⟨harrisUnitaryPeriodization Δ f, harrisUnitaryPeriodization_mem Δ hf hfc, ?_⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  change ∑ᶠ γ : Δ, f (γ.val * x) ≠ ∑ᶠ γ : Δ, f (γ.val * y)
  have hy : ∀ γ : Δ, f (γ.val * y) = 0 := by
    intro γ
    have hγ : γ.val * y ∉ tsupport b := fun hmem => hbs hmem (by
      change Quotient.mk _ (γ.val * y) = Quotient.mk _ y
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp)))
    simp [f, image_eq_zero_of_notMem_tsupport hγ]
  have hfinx := hasFiniteSupport_harrisUnitaryTranslates Δ hbc x
  have hre : (∑ᶠ γ : Δ, f (γ.val * x)) = ((∑ᶠ γ : Δ, b (γ.val * x) : ℝ) : ℂ) :=
    (map_finsum Complex.ofRealHom hfinx).symm
  have hle : (1 : ℝ) ≤ ∑ᶠ γ : Δ, b (γ.val * x) := by
    have := single_le_finsum (1 : Δ) hfinx (fun γ => hb0 _)
    simpa [hbx] using this
  rw [hre, finsum_congr hy, finsum_zero]
  intro h0
  have := congrArg Complex.re h0
  simp only [Complex.ofReal_re, Complex.zero_re] at this
  linarith

/-- **Smooth cutoff** for a cocompact discrete subgroup: a smooth compactly supported `β ≥ 0` on
the norm-one group whose translates by `Δ` sum to one at every point. -/
theorem exists_harrisUnitaryCutoff [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)] :
    ∃ β : G¹ → ℝ, (letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℝ) ∞ β) ∧
      HasCompactSupport β ∧ (∀ g, 0 ≤ β g) ∧ ∀ g, ∑ᶠ γ : Δ, β (γ.val * g) = 1 := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  choose b hb hbc _hbs hb0 hbx using fun x : G¹ => exists_harrisUnitaryBump x (Filter.univ_mem)
  have hopen : ∀ x, IsOpen (q '' support (b x)) := fun x =>
    (leftQuotient_isOpenQuotientMap Δ).isOpenMap _ ((hb x).continuous.isOpen_support)
  have hcover : (univ : Set (LeftQuotient Δ)) ⊆ ⋃ x, q '' support (b x) := by
    intro z _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact mem_iUnion.2 ⟨x, x, by simp [mem_support, hbx x], rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  let β₀ : G¹ → ℝ := fun g => ∑ x ∈ t, b x g
  have hβ₀ : ContMDiff IU 𝓘(ℝ, ℝ) ∞ β₀ := contMDiff_finsetSum fun x _ => hb x
  have hβ₀c : HasCompactSupport β₀ := by
    have key : ∀ s : Finset G¹, HasCompactSupport fun g => ∑ x ∈ s, b x g := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.zero
      | insert a s ha ih =>
        convert (hbc a).add ih using 1
        ext g
        simp [Finset.sum_insert ha]
    exact key t
  have hβ₀0 : ∀ g, 0 ≤ β₀ g := fun g => Finset.sum_nonneg fun x _ => hb0 x g
  let P : G¹ → ℝ := harrisUnitaryTranslateSum Δ β₀
  have hP : ContMDiff IU 𝓘(ℝ, ℝ) ∞ P := contMDiff_harrisUnitaryTranslateSum Δ hβ₀ hβ₀c
  have hPpos : ∀ g, 0 < P g := by
    intro g
    obtain ⟨x, hx, γ, hγ⟩ : ∃ x ∈ t, ∃ γ : Δ, b x (γ.val * g) ≠ 0 := by
      have hz := ht (mem_univ (q g))
      simp only [mem_iUnion] at hz
      obtain ⟨x, hx, y, hy, hyg⟩ := hz
      have hrel : y * g⁻¹ ∈ Δ := QuotientGroup.rightRel_apply.1 (Quotient.exact hyg.symm)
      refine ⟨x, hx, ⟨y * g⁻¹, hrel⟩, ?_⟩
      simpa using hy
    have hfin := hasFiniteSupport_harrisUnitaryTranslates Δ hβ₀c g
    have hle : β₀ (γ.val * g) ≤ P g := single_le_finsum γ hfin (fun δ => hβ₀0 _)
    have hlt : 0 < b x (γ.val * g) := lt_of_le_of_ne (hb0 x _) (Ne.symm hγ)
    have hle' : b x (γ.val * g) ≤ β₀ (γ.val * g) :=
      Finset.single_le_sum (fun y _ => hb0 y (γ.val * g)) hx
    linarith
  refine ⟨fun g => β₀ g / P g, hβ₀.div₀ hP fun g => (hPpos g).ne', ?_, ?_, ?_⟩
  · exact hβ₀c.mono fun g hg => by
      intro h0
      exact hg (by simp [h0])
  · exact fun g => div_nonneg (hβ₀0 g) (hPpos g).le
  · intro g
    have hPγ : ∀ γ : Δ, P (γ.val * g) = P g := fun γ =>
      harrisUnitaryTranslateSum_mul Δ β₀ γ g
    simp only [hPγ, div_eq_mul_inv]
    rw [← finsum_mul]
    exact mul_inv_cancel₀ (hPpos g).ne'

end Langlands.Shimura
