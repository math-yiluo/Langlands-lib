import Langlands.Representation.RealReductive.ChamberPointStandardFace
import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.CommonZeroTemperedFace
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # A common standard face for tempered matrix coefficients -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A chamber expansion and a compatible expansion along a standard face. -/
structure CompatibleFaceExpansion {P₀ P : ParabolicPair R} (h : P₀.StandardFace P)
    (f : G → ℂ) where
  chamber : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact)
  face : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
  isChamberExpansion : chamber.IsChamberExpansion f
  isFaceExpansion : face.IsFaceExpansion f
  chamberFinite : chamber.HasFiniteLeadingExponents
  faceFinite : face.HasFiniteLeadingExponents
  isRegrouping : face.IsRegrouping h chamber
  faceNonpos : ∀ ν ∈ face.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0

variable (P₀ : ParabolicPair R)

/-- The tempered chamber expansions of an irreducible unitary representation
admit a common standard face. Some matrix coefficient has a neutral exponent
on the face, and all minimal chamber exponents restricting to neutral ones
have strictly negative real part on the positive transverse directions. -/
def TemperedCommonFaceDataStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} → R.IsInnerType →
  ∀ (hmin : P₀.IsMinimal) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary → IsTempered R π μ →
      let V := harishChandraSpace R π.toFrechet
      let f (x y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
      ∃ (H₀ : P₀.splitPart) (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
        let P := P₀.chamberPointParabolic hmin H₀
        let h := P₀.chamberPointStandardFace hmin hH₀
        ∃ (E : ∀ x y, CompatibleFaceExpansion h (f x y)),
          (∀ x y, ∀ ν ∈ (E x y).chamber.exponents, ∀ H ∈ P₀.closedPositiveChamber, (ν H).re ≤ 0) ∧
          (∀ x y, ∀ ν ∈ (E x y).chamber.exponents, (ν H₀).re = 0 →
            ∀ T : P₀.splitPart, (∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 ≤ α T) →
              (∃ α ∈ P₀.positiveRoots, α H₀ = 0 ∧ 0 < α T) → (ν T).re < 0) ∧
          ∃ x y, ((E x y).face.neutralExponents P.regularElement).Nonempty

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
theorem temperedCommonFaceData : TemperedCommonFaceDataStatement.{u, v, w} P₀ := by
  intro hAsym hR hmin _ _ μ hμ π hirr hu htemp V f
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := hμ
  let _ : Nontrivial π.toFrechet.Space := hirr.1
  have hex (x y : V) := exists_temperedCoefficientExpansion hAsym hR P₀ hmin μ π hirr hu htemp x.val y.val
    (HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) x.property)
    (HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) y.property)
  choose E₀ hch hfin _ hle hfaces using hex
  let B : Set P₀.ComplexDual := {ν | ∃ x y : V, ν ∈ (E₀ x y).exponents}
  have hB : B.Nonempty := by
    obtain ⟨z, hz⟩ := exists_ne (0 : π.toFrechet.Space)
    have hopen : IsOpen {v : π.toFrechet.Space | v ≠ 0} := isOpen_ne
    obtain ⟨x, hx, hx0⟩ := (dense_harishChandraSpace R π.toFrechet).exists_mem_open hopen ⟨z, hz⟩
    let a : V := ⟨x, hx⟩
    let b : π.Space := hcSubtype R π a
    have hcont : Continuous (f a a) := (innerSL ℂ b).continuous.comp
      (π.continuous_action.comp (continuous_id.prodMk continuous_const))
    by_contra hn
    let F (t : ℝ) := f a a (P₀.splitPartExp (t • P₀.regularElement) : G)
    have hF : Continuous F := hcont.comp (continuous_subtype_val.comp
      (P₀.continuous_splitPartExp.comp (continuous_id.smul continuous_const)))
    have hFzero : Set.EqOn F (fun _ => 0) (Set.Ioi 0) := by
      intro t ht
      let H := t • P₀.regularElement
      have hH : H ∈ P₀.openPositiveChamber := fun α hα => by
        change 0 < α (t • P₀.regularElement)
        rw [map_smul, smul_eq_mul]
        exact mul_pos ht hα.2
      have hsum := (hch a a H hH (1, 1)).2
      have hzterm (ν : P₀.ComplexDual) : (E₀ a a).term ν (1, 1) H = 0 := by
        by_contra hne
        apply hn
        refine ⟨ν, a, a, (1, 1), H, ?_⟩
        intro he
        exact hne (by simp [term, he])
      rw [funext hzterm] at hsum
      simpa only [F, H, Subgroup.coe_one, one_mul, mul_one] using
        hsum.unique (hasSum_zero : HasSum (fun _ : P₀.ComplexDual => (0 : ℂ)) 0)
    have h0mem : (0 : ℝ) ∈ closure (Set.Ioi 0) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
    have h0 : F 0 = 0 := hFzero.closure hF continuous_const h0mem
    have hself : ⟪b, b⟫_ℂ = 0 := by
      simpa only [F, zero_smul, P₀.splitPartExp_zero, Subgroup.coe_one,
        b, hcSubtype_apply, f, map_one, one_apply_eq_self] using h0
    have hzero : b = 0 := inner_self_eq_zero.mp hself
    exact hx0 hzero
  obtain ⟨H₀, h, hstrict, hfacele, ν, hν, hν₀⟩ :=
    P₀.exists_commonZeroTemperedFace hmin B hB (fun ν ⟨x, y, hν⟩ => hle x y ν hν)
  let P := P₀.chamberPointParabolic hmin H₀
  have hH₀ : H₀ ∈ P₀.closedPositiveChamber := h.regular_mem
  choose EF hEF hfinF hreg using fun x y => hfaces x y P h
  let C (x y : V) : CompatibleFaceExpansion (P₀.chamberPointStandardFace hmin hH₀) (f x y) :=
    { chamber := E₀ x y
      face := EF x y
      isChamberExpansion := hch x y
      isFaceExpansion := hEF x y
      chamberFinite := hfin x y
      faceFinite := hfinF x y
      isRegrouping := hreg x y
      faceNonpos := by
        intro ξ hξ H hH
        rw [(hreg x y).1] at hξ
        obtain ⟨η, hη, rfl⟩ := hξ
        exact hfacele η ⟨x, y, hη⟩ H hH }
  refine ⟨H₀, hH₀, C, hle, ?_, ?_⟩
  · intro x y ξ hξ
    exact hstrict ξ ⟨x, y, hξ⟩
  · obtain ⟨x, y, hxy⟩ := hν
    exact ⟨x, y, h.restrictExponent ν, (hreg x y).1.symm ▸ Set.mem_image_of_mem _ hxy,
      hν₀ P.regularElement⟩

end Langlands.RealReductive.CoefficientExpansion
