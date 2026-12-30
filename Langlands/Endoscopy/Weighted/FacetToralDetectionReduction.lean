import Langlands.Endoscopy.Weighted.FacetToralDetectionInputs
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.LocalField.FiniteGaloisExtensionValuation
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Recovering a position from a diagonal geometric filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace ToralDetection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

/-- A finite value over the separable closure is rational, with no restriction
on the denominator. -/
theorem finite_value {x : K} (hx : x ≠ 0) : ∃ q : ℚ, ν x = ((q : ℝ) : WithTop ℝ) := by
  let E := FiniteGaloisIntermediateField.adjoin F ({x} : Set K)
  have hxE : x ∈ E.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin F ({x} : Set K) rfl
  let y : E := ⟨x, hxE⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ := LocalField.algebraicExtensionAddValuation_exists_lattice_value F E hy
  refine ⟨(n : ℚ) / (Module.finrank F E : ℚ), ?_⟩
  have e := LocalField.algebraicExtensionAddValuation_algHom F E K E.toIntermediateField.val y
  rw [hn] at e
  push_cast
  exact e

private theorem shift_iff (d q : ℚ) (v : WithTop ℝ) :
    (((d - q : ℚ) : ℝ) : WithTop ℝ) ≤ v ↔
      ((d : ℝ) : WithTop ℝ) ≤ v + ((q : ℝ) : WithTop ℝ) := by
  induction v using WithTop.recTopCoe with
  | top => simp
  | coe v =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe, Rat.cast_sub]
    exact sub_le_iff_le_add

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

open PositionDescent in
/-- On a nonzero line the whole geometric filtration is given by one
rational shift of the scalar valuation. -/
theorem line_depth (C : Chart R P) (v : ToralPoint D ℚ)
    (Y : Additive (lieKernel C.G K)) (hY : Y ≠ 0) :
    ∃ q : ℚ, ∀ (d : ℚ) (c : K), C.splitBound v d (c • Y) ↔
      (((d - q : ℚ) : ℝ) : WithTop ℝ) ≤ ν c := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := D.X)
  let f : s ⊕ R → K := Sum.elim (fun j => (C.expand.symm Y).1 j.val) (C.expand.symm Y).2
  let w : s ⊕ R → ℚ := Sum.elim (fun _ => 0) (fun a => v (D.datum.root a))
  let κ (j : s ⊕ R) := ν (f j) + ((w j : ℝ) : WithTop ℝ)
  have htest (d : ℚ) (c : K) : C.splitBound v d (c • Y) ↔
      ∀ j, ((d : ℝ) : WithTop ℝ) ≤ ν c + κ j := by
    rw [Chart.splitBound, toral_bound_iff hs, map_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, AddValuation.map_mul]
    constructor
    · rintro ⟨ht, hr⟩ (j | a)
      · simpa [κ, f, w] using ht j.val (Finset.mem_coe.mpr j.property)
      · simpa only [κ, f, w, Sum.elim_inr, add_assoc] using
          (rootDepth_le_iff v d a _).mp (hr a)
    · intro h
      constructor
      · intro χ hχ
        simpa [κ, f, w] using h (Sum.inl ⟨χ, Finset.mem_coe.mp hχ⟩)
      · intro a
        apply (rootDepth_le_iff v d a _).mpr
        simpa only [κ, f, w, Sum.elim_inr, add_assoc] using h (Sum.inr a)
  have hne : ∃ j, f j ≠ 0 := by
    by_contra! hz
    apply hY
    apply C.expand.symm.injective
    rw [map_zero]
    apply Prod.ext
    · apply LinearMap.ext
      intro χ
      have htop := (toral_bound_iff hs (C.expand.symm Y).1 ⊤).mpr
        (fun x hx => by
          have h0 : (C.expand.symm Y).1 x = 0 := hz (Sum.inl ⟨x, Finset.mem_coe.mp hx⟩)
          rw [h0, AddValuation.map_zero]) χ
      by_contra h0
      exact ((ν).ne_top_iff.mpr h0) (top_le_iff.mp htop)
    · exact funext fun a => hz (Sum.inr a)
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨j, -, hj⟩ := Set.exists_min_image Set.univ κ (Set.toFinite _)
    ⟨j₀, Set.mem_univ _⟩
  have hfj : f j ≠ 0 := by
    intro h
    have hle := hj j₀ (Set.mem_univ _)
    obtain ⟨b, hb⟩ := finite_value hj₀
    simp [κ, h, hb] at hle
  obtain ⟨b, hb⟩ := finite_value hfj
  have he : κ j = (((b + w j : ℚ) : ℝ) : WithTop ℝ) := by
    unfold κ
    rw [hb, ← WithTop.coe_add, Rat.cast_add]
  refine ⟨b + w j, fun d c => ?_⟩
  rw [htest, shift_iff, ← he]
  exact ⟨fun h => h j, fun h j' => h.trans (add_le_add le_rfl (hj j' (Set.mem_univ _)))⟩

end ToralDetection

open SubsystemMotion in
/-- The three geometric inputs recognize the pulled-back filtration. -/
theorem facetToralDetectionReduction :
    FacetToralDetectionReductionStatement.{i,x,y,r,u} := by
  intro hsep hrel hvol D R U k _ _ N hp hr F _ _ _ _ A B P C W hC v z hz
  classical
  let : Fintype R := Fintype.ofFinite R
  have hne (a : R) : adjoint C.G (SeparableClosure F) z (C.root a) ≠ 0 := by
    intro h
    have e := congrArg (adjoint C.G (SeparableClosure F) z⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, map_zero] at e
    exact C.root_ne_zero a e
  choose q hq using fun a => ToralDetection.line_depth C v _ (hne a)
  have hb : ∀ d Y, C.splitBound v d (adjoint C.G (SeparableClosure F) z Y) ↔
      rootBound C q d Y := by
    intro d Y
    rw [hsep hp hr hC v z hz d Y, rootBound]
    exact and_congr_right fun _ => forall_congr' fun a => hq a d _
  obtain ⟨hopp, hadd⟩ := hrel hp hr hC v z q hb
  have hsum := hvol v z q (fun d Y => (hb d Y).mp)
  obtain ⟨w, hw⟩ := exists_toral_of_root_inequalities C q hopp hadd hsum
  exact ⟨w, fun d Y => (hb d Y).trans (splitBound_iff_rootBound hw d Y).symm⟩

end Langlands.Endoscopy.Weighted.Facet
