import Langlands.Stabilization.Geometric.GeometricLeviExpansion
import Langlands.Stabilization.Geometric.SplittingFactors
import Langlands.Stabilization.Ordinary.TestRestrictions

/-! # Simplification of the geometric expansions on two-place tests -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GMFamily Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

section

variable {ι T : Type*} [AddCommGroup T] [Module ℂ T]

/-- One class of product tests, allowing different local spaces at different places. -/
structure TraceProducts (ι T : Type*) [AddCommGroup T] [Module ℂ T] where
  H : ι → Type*
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module ℂ (H i)]
  prod : MultilinearMap ℂ H T
  cusp : ∀ i, Submodule ℂ (H i)

namespace TraceProducts

attribute [instance] TraceProducts.add TraceProducts.mod

variable {I : Type*} (P : I → TraceProducts ι T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (W : T →ₗ[ℂ] ℂ)

/-- Span over all classes, e.g. over the choice of a single almost compact factor. -/
def cuspidal : Submodule ℂ T := ⨆ k, twoPlace (P k).prod (P k).cusp

/-- A splitting identity for each separation of two specified places into
different blocks. Proper terms in a block factor through a constant term
that vanishes when the specified component is cuspidal. -/
def Splits : Prop :=
  IsRootSet R ∧ IsLeviSpace R a ∧ a ≠ centralSpace R ∧
  ∀ k i j, i ≠ j → ∃ (B : Set ι) (hi : i ∈ B) (hj : j ∉ B)
    (n : Submodule ℝ E → Submodule ℝ E → ℕ)
    (U : Submodule ℝ E → (∀ v : B, (P k).H v) → ℂ)
    (V : Submodule ℝ E → (∀ v : ↥(Bᶜ), (P k).H v) → ℂ),
    (∀ L ∈ leviSpaces R a, L ≠ centralSpace R →
      ∀ x, x ⟨i, hi⟩ ∈ (P k).cusp i → U L x = 0) ∧
    (∀ K ∈ leviSpaces R a, K ≠ centralSpace R →
      ∀ y, y ⟨j, hj⟩ ∈ (P k).cusp j → V K y = 0) ∧
    ∀ f, W ((P k).prod f) = geometricSplit R a
      (fun L K => (n L K : ℂ)⁻¹ * U L (fun v => f v) * V K (fun v => f v))

variable {P R a W}

theorem Splits.vanish (h : Splits P R a W) : cuspidal P ≤ LinearMap.ker W := by
  obtain ⟨hR, ha, hp, hs⟩ := h
  apply iSup_le
  intro k
  apply products_le.mpr
  rintro f ⟨i, j, hij, hi, hj⟩
  obtain ⟨B, hiB, hjB, n, U, V, hU, hV, he⟩ := hs k i j hij
  rw [LinearMap.mem_ker, he]
  rw [geometricSplit_extremes hR ha hp]
  · rw [hV a (self_mem_leviSpaces hR ha) hp _ hj, hU a (self_mem_leviSpaces hR ha) hp _ hi]
    simp
  intro L hL K _ hl _ _
  rw [hU L hL hl _ hi]
  simp

end TraceProducts
end

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A} (X : GeometricLeviExpansion.{u,v,w,r,s} L)
    (T : GeometricTrace A) (f : A.T.space)

/-- Stable support of the residual on a smaller group, using comparison on
the induced domain and the compatibility of restriction with stable indices. -/
theorem OrbitalLevis.stable_cover (L : OrbitalLevis A)
    (hc : A.C.Covers orbital L.ΓE L.ΔE) (hg : L.OrbitalComparison)
    (hr : ∀ i, (L.levi i).RestrictionLaws) :
    A.C.Covers orbital Set.univ A.D.Δ := by
  refine ⟨fun _ _ => trivial, fun _ _ => trivial, ?_⟩
  intro h δ hn
  have hδ : δ ∈ L.Δ := by
    by_contra hd
    exact hn (hg.2 h δ (hc.2.2 h δ hn) hd)
  rcases hδ with hd | ⟨i, ν, hν, he⟩
  · exact hd.2
  · exact ((hr i).2.2 δ ν he).mpr hν.2

namespace GeometricTrace

variable {I ι : Type*} (P : I → TraceProducts ι A.T.space)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : L.Index → Submodule ℝ E)
    (ho : GeometricExpansionStatement.{u,v,w,r}) (hs : A.C.FormSupport orbital)
    (hf : f ∈ TraceProducts.cuspidal P)

include ho hs hf in
/-- Apply the ordinary geometric expansion after eliminating each proper Levi. -/
theorem invariant_cuspidal
    (hex : T.invariant f - A.C.invariantForm orbital f =
      ∑ᶠ j, X.ratio j * ∑ᶠ γ ∈ (X.inner j).Γ, (L.levi j).M.C.a γ * X.I j γ f)
    (hsp : ∀ j, ∀ γ ∈ (X.inner j).Γ, TraceProducts.Splits P R (a j) (X.I j γ)) :
    T.invariant f = ∑ᶠ γ, A.C.a γ * A.D.invariant γ f := by
  have hz : T.invariant f = A.C.invariantForm orbital f := by
    apply sub_eq_zero.mp
    rw [hex]
    refine finsum_eq_zero_of_forall_eq_zero fun j => mul_eq_zero_of_right _ ?_
    refine finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ => mul_eq_zero_of_right _ ?_
    exact (hsp j γ hγ).vanish hf
  have hc : A.C.Covers orbital Set.univ Set.univ :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
  rw [hz, (((ho A.C).1 orbital hs).2.2.2.2.2 _ _ hc).1 f, finsum_mem_univ]
  rfl

include ho hs hf in
/-- The proper auxiliary distributions vanish by local comparison.
The identity distributions at proper Levis vanish by splitting.
Global comparison removes the nonstable orbital coordinates. -/
theorem residual_cuspidal (h : A.G.toMultipleGroup.IsQuasiSplit)
    (hex : T.residualDifference h f = X.stableSum f) (hl : X.StableLocal)
    (hsp : ∀ j δ, TraceProducts.Splits P R (a j) (X.S j (.inr ⟨X.quasiSplit h j⟩) δ))
    (hc : A.C.Covers orbital L.ΓE L.ΔE) (hg : L.OrbitalComparison)
    (hr : ∀ i, (L.levi i).RestrictionLaws) :
    T.residual h f = ∑ᶠ δ : ↥A.D.Δ, A.C.stable orbital h δ * A.D.endoscopic δ.val f := by
  have hz : T.residual h f = A.C.residualForm orbital h f := by
    apply sub_eq_zero.mp
    change T.residualDifference h f = 0
    rw [hex]
    refine finsum_eq_zero_of_forall_eq_zero fun j => mul_eq_zero_of_right _ ?_
    refine finsum_eq_zero_of_forall_eq_zero fun d => mul_eq_zero_of_right _ ?_
    refine finsum_eq_zero_of_forall_eq_zero fun i => mul_eq_zero_of_right _ ?_
    cases d with
    | inl e =>
      change X.S j (.inl e) i f = 0
      rw [hl.2 j e.val i, LinearMap.zero_apply]
    | inr e => exact (hsp j i).vanish hf
  have cover := L.stable_cover hc hg hr
  rw [hz, (((ho A.C).1 orbital hs).2.2.2.2.2 _ _ cover).2.2.1 h f,
    ← finsum_set_coe_eq_finsum_mem]
  rfl

end GeometricTrace
end Langlands.Stabilization.Geometric
