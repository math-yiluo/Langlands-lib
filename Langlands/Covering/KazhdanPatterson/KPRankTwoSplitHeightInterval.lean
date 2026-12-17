import Langlands.Covering.KazhdanPatterson.KPRankTwoQuotientCutoff
import Langlands.Global.AdelicEisensteinCompactBounds

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "H₀" => height hi hK hρ
open Filter

variable (α : characterLattice T) (Y : V T)
local notation "E" => RealTorusSpace.eval T α
variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
open MeasureTheory
open scoped TensorProduct

/-- The simple-root coordinate in units of the direction of the cutoff. -/
def cutoffCoordinate (x : H) : ℝ := E (H₀ x) / E Y

local notation "z" => cutoffCoordinate hi hK hρ α Y
local notation "A" => HeightCutoff hi hK hρ α Y

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
theorem continuous_cutoffCoordinate : Continuous (z) := by
  have hc : Continuous fun g : H => E (H₀ g) := by
    simp only [eval_eq_pair]
    exact Idempotence.continuous_pair_height hi hK hρ _
  exact hc.div_const _

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hY in
theorem heightCutoff_iff_coordinates (R : ℝ) (x : H) :
    x ∈ A R ↔ ∀ δ ∈ Γ, z (δ * x) ≤ R := by
  simp only [HeightCutoff, mem_ofPred_eq, cutoffCoordinate, div_le_iff₀ hY]

variable {c : ℝ} (hc : CommonCuspHeight hi hK hρ c)

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hα hY hc in
private theorem deep_coordinate_eq (x : H) {r s : H} (hr : r ∈ Γ) (hs : s ∈ Γ)
    (hr' : c / E Y < z (r * x)) (hs' : c / E Y < z (s * x)) :
    z (r * x) = z (s * x) := by
  obtain ⟨b, _, hb⟩ := hc x
  have h (u : H) (hu : u ∈ Γ) (hd : c / E Y < z (u * x)) : H₀ (u * x) = H₀ (b * x) := by
    apply hb u hu
    simpa only [hα, Set.forall_mem_singleton] using (div_lt_div_iff_of_pos_right hY).mp hd
  rw [cutoffCoordinate, cutoffCoordinate, h r hr hr', h s hs hs']

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hα hY hc in
/-- A rank-one height cutoff eventually contains each compact set, uniformly
for all the rational translates in its definition. -/
theorem eventually_subset_heightCutoff {C : Set H} (hC : IsCompact C) :
    ∀ᶠ R : ℝ in atTop, C ⊆ A R := by
  obtain ⟨r,hr,hr'⟩ := hc 1
  have hb (δ : H) (hδ : δ ∈ Γ) : z δ ≤ max (c / E Y) (z r) := by
    rcases le_or_gt (z δ) (c / E Y) with hl | hl
    · exact hl.trans (le_max_left _ _)
    have he := hr' δ hδ (by
      simpa only [hα, Set.forall_mem_singleton, mul_one] using (div_lt_div_iff_of_pos_right hY).mp hl)
    simp only [mul_one] at he
    exact (show z δ = z r by rw [cutoffCoordinate, cutoffCoordinate, he]).le.trans (le_max_right _ _)
  obtain ⟨b,hb'⟩ := (hK.isCompact.mul hC).bddAbove_image (continuous_cutoffCoordinate hi hK hρ α Y).continuousOn
  filter_upwards [eventually_ge_atTop (max (c / E Y) (z r) + b)] with R hR
  intro x hx
  rw [heightCutoff_iff_coordinates hi hK hρ α Y hY]
  intro δ hδ
  obtain ⟨k,hk,he⟩ := hK.exists_height_mul_eq_add δ x
  have he' : z (δ * x) = z δ + z (k * x) := by
    obtain ⟨m,hm⟩ := hρ.surjective ((1 : ℝ) ⊗ₜ[ℤ] α)
    simp only [cutoffCoordinate, height, eval_eq_pair, ← hm, pair_toA0, he, map_add, add_div]
  rw [he']
  exact (add_le_add (hb δ hδ) (hb' ⟨k * x, mul_mem_mul hk hx, rfl⟩)).trans hR

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hα hY hc in
/-- Along a line shifting the heights of two rational flags in opposite
directions, the full cutoff is eventually the interval between those two walls.
The threshold works for all base points in a fixed compact set. -/
theorem heightCutoff_split_interval {C : Set H} (hC : IsCompact C)
    {w : H} (hw : w ∈ Γ) {a : ℝ → H} (ha : Continuous a)
    (h₁ : ∀ t x, z (a t * x) = t + z x)
    (h₂ : ∀ t x, z (w * (a t * x)) = -t + z (w * x)) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ C,
      {t | a t * x ∈ A R} = Icc (z (w * x) - R) (R - z x) ∧
      volume.real {t | a t * x ∈ A R} = 2 * R - (z x + z (w * x)) := by
  have hz := continuous_cutoffCoordinate hi hK hρ α Y
  obtain ⟨b,hb⟩ := (hC.union (hC.image (continuous_const (y := w) |>.mul continuous_id))).bddAbove_image
    hz.abs.continuousOn
  let d := c / E Y
  let M := d + b
  have hD := ((isCompact_Icc (a := -M) (b := M)).image ha).mul hC
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop d,
    eventually_subset_heightCutoff hi hK hρ α Y hα hY hc hD] with R hR hd hD'
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (show |z x| ≤ b from hb ⟨x, Or.inl hx, rfl⟩)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp (show |z (w * x)| ≤ b from hb ⟨w*x, Or.inr ⟨x,hx,rfl⟩, rfl⟩)
  have he : {t | a t * x ∈ A R} = Icc (z (w * x) - R) (R - z x) := by
    ext t
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · intro h
      rw [heightCutoff_iff_coordinates hi hK hρ α Y hY] at h
      have hp := h 1 (Γ).one_mem
      have hm := h w hw
      rw [one_mul, h₁] at hp
      rw [h₂] at hm
      constructor <;> linarith
    rintro ⟨hl,hu⟩
    by_cases ht : t ∈ Icc (-M) M
    · exact hD' (mul_mem_mul (mem_image_of_mem a ht) hx)
    obtain ⟨s,hs,hs₁,hs₂⟩ : ∃ s ∈ Γ, d < z (s * (a t * x)) ∧ z (s * (a t * x)) ≤ R := by
      rcases lt_or_ge t (-M) with hm | hm
      · refine ⟨w, hw, ?_⟩
        rw [h₂]
        dsimp only [M] at hm
        constructor <;> linarith
      have hp : M < t := lt_of_not_ge fun h => ht ⟨hm,h⟩
      refine ⟨1, (Γ).one_mem, ?_⟩
      rw [one_mul, h₁]
      dsimp only [M] at hp
      constructor <;> linarith
    rw [heightCutoff_iff_coordinates hi hK hρ α Y hY]
    intro δ hδ
    rcases le_or_gt (z (δ * (a t * x))) d with h | h
    · exact h.trans hd
    rw [deep_coordinate_eq hi hK hρ α Y hα hY hc _ hδ hs h hs₁]
    exact hs₂
  refine ⟨he, ?_⟩
  rw [he, Real.volume_real_Icc_of_le (by linarith : z (w * x) - R ≤ R - z x)]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
