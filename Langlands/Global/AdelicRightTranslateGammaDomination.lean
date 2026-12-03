import Langlands.Global.AdelicRelativeTruncationGammaTermConeFit
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.ArthurTruncationRightTranslate

/-! # Domination of the translated cutoff by finitely many fixed cutoffs

For translating elements in a compact set, the relative weight coordinates
of the displacement lie in a fixed box. At a point where the coefficient is
nonzero, some corner of that box gives precisely the same coefficient.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints ArthurParabolicSpaces ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Points" => AdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "H₀" => height hi hK hρ
local notation "Γ'[" R "," P "]" => ArthurRelative.gammaPrime hG hi ν D R P
local notation "Γs[" R "," P "]" => rightTranslateGammaPrime hG hi D hK hρ R P
local notation "wt[" P "," α "]" => weight hG hi ν D (P : Set Roots) α

omit [NumberField F] in
include hν in
private theorem gammaPrime_exists_boxCorner {R P : Finset Roots} (hRP : R ⊆ P)
    (hP : (P : Set Roots) ⊆ Δ) (B : (P \ R : Finset Roots) → ℝ)
    (H X : V T) (hX : ∀ α : (P \ R : Finset Roots), |wt[P,α.val] X| ≤ B α)
    (hnz : Γ'[R,P] H X ≠ 0) :
    ∃ ε : (P \ R : Finset Roots) → Bool, Γ'[R,P] H X =
      Γ'[R,P] H (splitCoordinateVector hG hi ν D R P hP
        (fun α => if ε α then B α else -B α)) := by
  let r (a : Roots) := eval T a (levelProjection hG hi ν D (R : Set Roots) H)
  let ε (α : (P \ R : Finset Roots)) := decide (0 < r α.val)
  let Y := splitCoordinateVector hG hi ν D R P hP (fun α => if ε α then B α else -B α)
  refine ⟨ε, ?_⟩
  rw [gammaPrime_eq_prod hG hi D hRP hP H X] at hnz ⊢
  rw [gammaPrime_eq_prod hG hi D hRP hP H Y]
  refine Finset.prod_congr rfl fun a ha => ?_
  let α : (P \ R : Finset Roots) := ⟨a, ha⟩
  have hterm : ((if 0 < r a then 1 else 0) -
      (if 0 < wt[P,a] (H - X) then 1 else 0) : ℤ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hnz a ha
  have hY : wt[P,a] Y = if 0 < r a then B α else -B α := by
    change wt[P,α.val] Y = _
    rw [weight_splitCoordinateVector hG hi D hν hRP hP]
    simp [ε, α]
  obtain ⟨hl, hu⟩ := abs_le.mp (hX α)
  change ((if 0 < r a then 1 else 0) - (if 0 < wt[P,a] (H - X) then 1 else 0) : ℤ) =
    ((if 0 < r a then 1 else 0) - (if 0 < wt[P,a] (H - Y) then 1 else 0) : ℤ)
  by_cases hr : 0 < r a
  · have hx : ¬ 0 < wt[P,a] (H - X) := fun h => hterm (by
      simp only [ite_eq_left hr, ite_eq_left h, sub_self])
    have hy : ¬ 0 < wt[P,a] (H - Y) := by
      rw [map_sub, hY, ite_eq_left hr]
      rw [map_sub] at hx
      change wt[P,a] X ≤ B α at hu
      linarith
    simp only [ite_eq_left hr, ite_eq_right hx, ite_eq_right hy]
  · have hx : 0 < wt[P,a] (H - X) := by
      by_contra h
      exact hterm (by simp only [ite_eq_right hr, ite_eq_right h, sub_self])
    have hy : 0 < wt[P,a] (H - Y) := by
      rw [map_sub, hY, ite_eq_right hr]
      rw [map_sub] at hx
      change -B α ≤ wt[P,a] X at hl
      linarith
    simp only [ite_eq_right hr, ite_eq_left hx, ite_eq_left hy]

omit [Mono i.hom.hom.left] in
private theorem exists_height_displacement (y s : Points) :
    ∃ k ∈ K, H₀ (y * s) - H₀ y = H₀ (k * s) := by
  obtain ⟨p, k, hk, rfl⟩ := hK.exists_eq y
  refine ⟨k, hk, ?_⟩
  simp only [height, mul_assoc, hK.height_map_mul, hK.height_of_mem hk, add_zero, toA0, map_add,
    LinearMap.add_comp, add_sub_cancel_left]

/-- Every nonzero translated cutoff with translating element in a compact set
equals the cutoff at one of finitely many fixed displacements. -/
def RightTranslateGammaPrimeDominationStatement : Prop :=
  ∀ (R P : Finset Roots), R ⊆ P → (P : Set Roots) ⊆ Δ →
  ∀ (T₁ T₂ : V T) (S : Set Points), IsCompact S →
    ∃ corners : ((P \ R : Finset Roots) → Bool) → V T,
      ∀ y s : Points, s ∈ S → Γs[R,P] T₁ T₂ y s ≠ 0 →
        ∃ ε, Γs[R,P] T₁ T₂ y s = Γ'[R,P] (H₀ y - T₁) (corners ε)

include hν in
theorem rightTranslateGammaPrimeDomination :
    RightTranslateGammaPrimeDominationStatement hG hi D hK hρ := by
  intro R P hRP hP T₁ T₂ S hS
  let C := (fun z : Points × Points => z.1 * z.2) '' ((K : Set Points) ×ˢ S)
  have hC : IsCompact C := (hK.isCompact.prod hS).image (continuous_fst.mul continuous_snd)
  let f (α : (P \ R : Finset Roots)) (g : Points) := wt[P,α.val] (T₂ - T₁ - H₀ g)
  have hf (α : (P \ R : Finset Roots)) : Continuous (f α) := by
    simp only [f, map_sub]
    exact continuous_const.sub (continuous_linear_height hi hK hρ _)
  choose B hB using fun α => hC.exists_bound_of_continuousOn (hf α).continuousOn
  refine ⟨fun ε => splitCoordinateVector hG hi ν D R P hP
    (fun α => if ε α then B α else -B α), fun y s hs hne => ?_⟩
  obtain ⟨k, hk, he⟩ := exists_height_displacement hi hK hρ y s
  have hbound (α : (P \ R : Finset Roots)) :
      |wt[P,α.val] (T₂ - T₁ - H₀ (k * s))| ≤ B α := by
    simpa only [Real.norm_eq_abs, f] using hB α (k * s) ⟨(k, s), ⟨hk, hs⟩, rfl⟩
  simp only [rightTranslateGammaPrime, he] at hne ⊢
  exact gammaPrime_exists_boxCorner hG hi hν D hRP hP B _ _ hbound hne

include hν in
/-- Absolute integrability for fixed-displacement cutoffs implies integrability
of the translated kernel, once it is almost everywhere strongly measurable. -/
theorem integrable_mul_rightTranslateGammaPrime_of_fixed {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Measure Ω) {R P : Finset Roots} (hRP : R ⊆ P) (hP : (P : Set Roots) ⊆ Δ)
    (T₁ T₂ : V T) (S : Set Points) (hS : IsCompact S) (y s : Ω → Points)
    (hs : ∀ x, s x ∈ S) (f : Ω → ℂ)
    (hf : AEStronglyMeasurable (fun x => f x * (Γs[R,P] T₁ T₂ (y x) (s x) : ℂ)) μ₀)
    (hint : ∀ X : V T, Integrable (fun x => f x * (Γ'[R,P] (H₀ (y x) - T₁) X : ℂ)) μ₀) :
    Integrable (fun x => f x * (Γs[R,P] T₁ T₂ (y x) (s x) : ℂ)) μ₀ := by
  obtain ⟨corners, hc⟩ := rightTranslateGammaPrimeDomination hG hi hν D hK hρ R P hRP hP T₁ T₂ S hS
  let g (ε : (P \ R : Finset Roots) → Bool) (x : Ω) :=
    ‖f x * (Γ'[R,P] (H₀ (y x) - T₁) (corners ε) : ℂ)‖
  have hg : Integrable (fun x => ∑ ε, g ε x) μ₀ :=
    integrable_finsetSum _ fun ε _ => (hint (corners ε)).norm
  refine hg.mono' hf (ae_of_all _ fun x => ?_)
  by_cases h : Γs[R,P] T₁ T₂ (y x) (s x) = 0
  · simp only [h, Int.cast_zero, mul_zero, norm_zero]
    exact Finset.sum_nonneg fun ε _ => norm_nonneg _
  · obtain ⟨ε, hε⟩ := hc (y x) (s x) (hs x) h
    rw [hε]
    exact Finset.single_le_sum (f := fun ε => g ε x) (fun u _ => norm_nonneg _) (Finset.mem_univ ε)

end Langlands.Global.ArthurTruncation
