import Langlands.Representation.Hecke.FiniteSampling
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Representation.Hecke.UnitaryCornerCharacter

/-! # Common finite samples for a Hecke corner element and its adjoint -/

noncomputable section

namespace Langlands.Hecke

open HarmonicAnalysis MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {K : OpenSubgroup G} {hK : IsCompact (K : Set G)}

/-- The inverse points with conjugate weights. -/
def FiniteActionSamples.adjoint (S : FiniteActionSamples G) : FiniteActionSamples G :=
  ⟨S.size, fun i => (S.points i)⁻¹, fun i => conj (S.coefficients i)⟩

/-- One list computes the action of a corner element on all right `K`-invariant
scalar functions. -/
def IsCornerSampling (f : HeckeAlgebra.Corner μ K hK) (S : FiniteActionSamples G) : Prop :=
  ∀ a : G → ℂ, (∀ (k : K) g, a (g * (k : G)) = a g) →
    (∫ g, f g * a g ∂μ) = ∑ i, S.coefficients i * a (S.points i)

/-- Refining the right cosets by left cosets gives a common list for the
forward and adjoint actions. -/
theorem exists_adjoint_cornerSampling [IsInvInvariant μ]
    (f : HeckeAlgebra.Corner μ K hK) :
    ∃ S : FiniteActionSamples G, IsCornerSampling f S ∧ IsCornerSampling (star f) S.adjoint := by
  let A := {a : G → ℂ // ∀ g x : G, g⁻¹ * x ∈ K → g * x⁻¹ ∈ K → a x = a g}
  let H (g : G) (a : A) := f g * a.val g
  have hH : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g
    refine ⟨((fun x => g⁻¹ * x) ⁻¹' (K : Set G)) ∩ ((fun x => g * x⁻¹) ⁻¹' (K : Set G)),
      (K.isOpen.preimage (continuous_const.mul continuous_id)).inter
        (K.isOpen.preimage (continuous_const.mul continuous_inv)), by simp, ?_⟩
    intro x hx
    funext a
    have he := HeckeAlgebra.Corner.rightInvariant μ K hK f ⟨g⁻¹ * x, hx.1⟩ g
    simpa only [mul_inv_cancel_left] using congrArg₂ (· * ·) he (a.property g x hx.1 hx.2)
  have hc : HasCompactSupport H := by
    have hf : HasCompactSupport (fun g => f g) :=
      (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f)).hasCompactSupport
    exact hf.smul_right
  let E := finiteSchwartzExpansion H hH hc
  let S : FiniteActionSamples G := ⟨E.size, E.samples,
    fun i => (∫ g, E.functions i g ∂μ) * f (E.samples i)⟩
  have hS (a : A) : (∫ g, f g * a.val g ∂μ) = ∑ i, S.coefficients i * a.val (S.points i) := by
    change (∫ g, H g a ∂μ) = ∑ i, ((∫ g, E.functions i g ∂μ) * f (E.samples i)) * a.val (E.samples i)
    rw [show (fun g => H g a) = (fun g => ∑ i, E.functions i g * H (E.samples i) a) from
      funext (E.expansion a)]
    rw [integral_finsetSum _ (fun i _ => ((E.functions i).integrable μ).mul_const _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const, mul_assoc]
  refine ⟨S, ?_, ?_⟩
  · intro a ha
    exact hS ⟨a, fun g x hx _ => by simpa using ha ⟨g⁻¹ * x, hx⟩ g⟩
  · intro a ha
    let b : A := ⟨fun g => conj (a g⁻¹), fun g x _ hx => by
      simpa using congrArg (conj : ℂ → ℂ) (ha ⟨g * x⁻¹, hx⟩ g⁻¹)⟩
    rw [← integral_inv_eq_self (fun g => star f g * a g) μ]
    have he := congrArg (conj : ℂ → ℂ) (hS b)
    rw [← integral_conj, _root_.map_sum] at he
    simpa only [b, HeckeAlgebra.Corner.star_apply, inv_inv, map_mul, starRingEnd_self_apply,
      FiniteActionSamples.adjoint] using he

/-- The same samples compute the corner action for every representation on
its smooth `K`-fixed vectors. -/
theorem IsCornerSampling.action {f : HeckeAlgebra.Corner μ K hK} {S : FiniteActionSamples G}
    (h : IsCornerSampling f S) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    (cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f x).val.val =
      ∑ i, S.coefficients i • ρ (S.points i) x.val.val := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero, _root_.map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (integratedAction_dual μ (smoothPart ρ) (isSmooth_smoothPart ρ)
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f)) x.val
    (L.comp (smoothVectors ρ).subtype)).trans ?_
  apply h (fun g => L (ρ g x.val.val))
  intro k g
  have hk : ρ (k : G) x.val.val = x.val.val := congrArg Subtype.val (x.property k)
  rw [map_mul, Module.End.mul_apply, hk]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ G E)
  (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)

local notation "C" => cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK
local notation "W" => fixedVectors (smoothPart ρ) K.toSubgroup

include hρ in
theorem inner_cornerAction_of_adjoint_sampling {f : HeckeAlgebra.Corner μ K hK}
    {S : FiniteActionSamples G} (h : IsCornerSampling f S) (h' : IsCornerSampling (star f) S.adjoint)
    (x y : W) : ⟪(C (star f) x).val.val, y.val.val⟫_ℂ = ⟪x.val.val, (C f y).val.val⟫_ℂ := by
  rw [h'.action, h.action, sum_inner, inner_sum]
  change ∑ i, ⟪conj (S.coefficients i) • ρ (S.points i)⁻¹ x.val.val, y.val.val⟫_ℂ = _
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, starRingEnd_self_apply, inner_smul_right,
    ← hρ (S.points i) (ρ (S.points i)⁻¹ x.val.val) y.val.val, Representation.self_inv_apply]

include hρ in
/-- For a normal corner element, the inverse sum on an eigenvector acts by
the conjugate eigenvalue. No simplicity of the eigenspace is needed. -/
theorem adjoint_sum_of_corner_eigenvector {f : HeckeAlgebra.Corner μ K hK}
    {S : FiniteActionSamples G} (h : IsCornerSampling f S) (h' : IsCornerSampling (star f) S.adjoint)
    (hn : f * star f = star f * f) (x : W) (c : ℂ) (hx : C f x = c • x) :
    ∑ i, conj (S.coefficients i) • ρ (S.points i)⁻¹ x.val.val = conj c • x.val.val := by
  let y : W := C (star f) x - conj c • x
  have hy : C f y = c • y := by
    have he := congrArg (fun z => C z x) hn
    simp only [map_mul, Module.End.mul_apply, hx, map_smul] at he
    unfold y
    rw [map_sub, he, map_smul, hx, smul_sub, smul_comm (conj c) c]
  have hz : ⟪y.val.val, y.val.val⟫_ℂ = 0 := by
    change ⟪(C (star f) x).val.val - conj c • x.val.val, y.val.val⟫_ℂ = 0
    rw [inner_sub_left, inner_cornerAction_of_adjoint_sampling ρ hρ h h', hy,
      inner_smul_left, starRingEnd_self_apply]
    exact sub_eq_zero.mpr (inner_smul_right _ _ _)
  have he := inner_self_eq_zero.mp hz
  change (C (star f) x).val.val - conj c • x.val.val = 0 at he
  rw [h'.action] at he
  exact sub_eq_zero.mp he

end Langlands.Hecke
