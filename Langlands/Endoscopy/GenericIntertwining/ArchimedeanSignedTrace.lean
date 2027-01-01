import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCenteredTwist

/-! # Complex graded traces on either orientation of a relative wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean ArchimedeanFactors
open ClassicalTits ClassicalWeight ClassicalPinned ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal Pointwise

theorem SmoothModel.Wall.Position.complexTrace_dual (xs : List (ℕ+ × ComplexBlocks))
    (t : ℝ) (w : ComplexWeil) :
    complexTrace (xs.map (fun x => (x.1, x.2.dual))) t w = complexTrace xs t w⁻¹ := by
  simp only [complexTrace, List.map_map, Function.comp_def, ComplexBlocks.dual,
    Langlands.LocalFactor.Archimedean.ComplexCharacterData.inverse_character,
    map_inv]
  rfl

namespace ArchimedeanClassical.RelativeGrading

variable {n : ℕ} {κ : Kind} {C L : Levi κ n} {P : Path (Weight n)}
  {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R}
  {j k : CompactLabel S} (D : RelativeGrading j k P)
  {δ : Module.Dual ℝ S.splitPart}

/-- Absolute lines in an oriented direction, allowing either sign in the initial chamber. -/
def signedLines (C : Levi κ n) (δ : Module.Dual ℝ S.splitPart) : Finset (Lattice n) :=
  (positive κ n ∪ -positive κ n).filter fun α => restrict C α ∈ D.weights.fibre δ

theorem signedLines_neg {α : Lattice n} :
    -α ∈ D.signedLines C (-δ) ↔ α ∈ D.signedLines C δ := by
  have hneg (β : Weight n) (γ : Module.Dual ℝ S.splitPart)
      (hβ : β ∈ D.weights.fibre γ) : -β ∈ D.weights.fibre (-γ) := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨P.neg_support hs, (D.weights.neg _ hs).trans (congrArg Neg.neg he)⟩
  have hf : -(restrict C α) ∈ D.weights.fibre (-δ) ↔ restrict C α ∈ D.weights.fibre δ :=
    ⟨fun h => by simpa only [neg_neg] using hneg _ _ h, hneg _ _⟩
  simp only [signedLines, Finset.mem_filter, Finset.mem_union, Finset.mem_neg', neg_neg, map_neg, hf]
  rw [or_comm]

variable (he : P.P₁ = positiveWeights C)

include he in
theorem signedLines_pos (hδ : δ ∈ (labeling S).pos (baseLabel S))
    {α : Lattice n} (ha : α ∈ D.signedLines C δ) : α ∈ positive κ n := by
  obtain ⟨hα, hβ⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hβ
  have hp := (D.weights.start _ hs).mpr (hd.symm ▸ hδ)
  rcases Finset.mem_union.mp hα with hα | hα
  · exact hα
  exfalso
  apply Finset.disjoint_left.mp P.disj₁ hp
  rw [Finset.mem_neg', he, ← map_neg]
  have hn := (Finset.mem_erase.mp (show restrict C α ∈ positiveWeights C from he ▸ hp)).1
  exact Finset.mem_erase.mpr ⟨by rw [map_neg, neg_ne_zero]; exact hn,
    Finset.mem_image_of_mem _ (Finset.mem_neg'.mp hα)⟩

include he in
theorem diagonalTrace_signed (hδ : δ ∈ (labeling S).pos (baseLabel S))
    (t : ℝ) (d : Fin n → ℂˣ) :
    D.diagonalTrace C δ t d = ∑ α ∈ D.signedLines C δ,
      (t : ℂ) ^ (D.degree (restrict C α)).val * ((torusOf d α).toMul : ℂ) := by
  have hmap : ∀ α ∈ D.signedLines C δ, restrict C α ∈ D.weights.fibre δ :=
    fun _ ha => (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap, diagonalTrace]
  apply Finset.sum_congr rfl
  intro β hβ
  have hf : (D.signedLines C δ).filter (fun α => restrict C α = β) = lines C β := by
    ext α
    rw [lines, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun ⟨ha, e⟩ => ⟨D.signedLines_pos he hδ ha, e⟩,
      fun ⟨ha, e⟩ => ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha, e.symm ▸ hβ⟩, e⟩⟩
  rw [hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α ha
  rw [(Finset.mem_filter.mp ha).2]

variable (hC : C.Standard) (htC : Twist.split.Fits C)
  (ψ : ClassicalAdjoint.Parameter C .split (1 : ComplexWeil →ₜ* ℂˣ)) (hψ : ψ.Bounded)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hd : ψ.RefinesDiagonal φ)

local notation "xs" => D.complexList hC (le_of_eq he) htC ψ hψ

include hd in
theorem complexTrace_pos (hδ : δ ∈ (labeling S).pos (baseLabel S)) (t : ℝ) (w : ComplexWeil) :
    Position.complexTrace (xs δ) t w = ∑ α ∈ D.signedLines C δ,
      (t : ℂ) ^ (D.degree (restrict C α)).val * φ.rootValue α w := by
  obtain ⟨d, htri, hv⟩ := Parameter.RefinesDiagonal.values ψ φ hd w
  rw [D.complex_trace hC (le_of_eq he) htC ψ hψ hδ t htri, D.diagonalTrace_signed he hδ]
  simp only [hv]

variable (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
  (hdeg : ∀ β, D.degree (-β) = D.degree β)

include hd ht h hdeg in
theorem complexTrace_neg (hδ : δ ∈ (labeling S).pos (baseLabel S)) (t : ℝ) (w : ComplexWeil) :
    Position.complexTrace ((xs δ).map fun v => (v.1, v.2.dual)) t w = ∑ α ∈ D.signedLines C (-δ),
      (t : ℂ) ^ (D.degree (restrict C α)).val * φ.rootValue α w := by
  rw [Position.complexTrace_dual, D.complexTrace_pos he hC htC ψ hψ φ hd hδ]
  apply Finset.sum_bij' (fun α _ => -α) (fun α _ => -α)
  · exact fun α _ => neg_neg α
  · exact fun α _ => neg_neg α
  · intro α _
    rw [map_neg, hdeg, Parameter.rootValue_neg]
    have hmul : φ.rootValue α w * φ.rootValue α w⁻¹ = 1 := by
      change φ.rootCharacter ht h α w * φ.rootCharacter ht h α w⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [← inv_eq_of_mul_eq_one_right hmul]
  · exact fun _ ha => D.signedLines_neg.mpr ha
  · intro α ha
    exact (D.signedLines_neg (C := C) (α := -α) (δ := δ)).mp (by rw [neg_neg]; exact ha)

include hd ht h hdeg in
theorem complex_expansion_signed (hδ : δ ∈ S.rootDirections.roots)
    (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)
    {I : Type*} (Γ : Finset I) (ι : I → Lattice n)
    (hi : Set.BijOn ι (↑Γ : Set I) ↑(D.signedLines C δ)) (p : I → Position)
    (hp : ∀ i ∈ Γ, (p i).ReadsComplex (D.degree (restrict C (ι i))) (φ.rootCharacter ht h (ι i))) :
    Position.Expansion 1 0
      ((D.spectrum (complexBlocks P hC (le_of_eq he) htC ψ hψ u m hm)).standard.blocks δ)
      (Γ.toList.map p) := by
  have hs (t : ℝ) (w : ComplexWeil) :
      (∑ α ∈ D.signedLines C δ, (t : ℂ) ^ (D.degree (restrict C α)).val * φ.rootValue α w) =
        (Γ.toList.map fun i => (t : ℂ) ^ (D.degree (restrict C (ι i))).val *
          φ.rootCharacter ht h (ι i) w).sum := by
    rw [Finset.sum_map_toList]
    exact (Finset.sum_bij (fun i _ => ι i) (fun _ h => hi.1 h)
      (fun _ hi' _ hj e => hi.2.1 hi' hj e) (fun _ h => by obtain ⟨i, h₁, h₂⟩ := hi.2.2 h; exact ⟨i, h₁, h₂⟩) (fun _ _ => rfl)).symm
  have aux (ys : List (ℕ+ × ComplexBlocks))
      (hys : ∀ t w, Position.complexTrace ys t w =
        ∑ α ∈ D.signedLines C δ, (t : ℂ) ^ (D.degree (restrict C α)).val * φ.rootValue α w) :=
    Position.expansion_of_complexTrace ys Γ.toList (fun i => D.degree (restrict C (ι i)))
      (fun i => φ.rootCharacter ht h (ι i)) p (fun t w => (hys t w).trans (hs t w))
      (fun i h => hp i (Finset.mem_toList.mp h))
  change Position.Expansion 1 0
    (((D.spectrum (complexBlocks P hC (le_of_eq he) htC ψ hψ u m hm)).blocks δ).standard) _
  by_cases hpos : δ ∈ (labeling S).pos (baseLabel S)
  · rw [spectrum, Path.Rays.graded_blocks _ _ _ hpos]
    simpa only [complexList, Path.Rays.spectrum, WallSpectrum.standard, WallSpectrum.complex,
      List.map_map, Function.comp_def, complexBlocks, complexModelAt, WallBlock.standard] using
      aux (xs δ) (D.complexTrace_pos he hC htC ψ hψ φ hd hpos)
  · have hn := (((labeling S).chamber (baseLabel S)).neg_mem hδ).mpr hpos
    have hneg := D.complexTrace_neg he hC htC ψ hψ φ hd ht h hdeg hn
    simp only [neg_neg] at hneg
    rw [← neg_neg δ, RootSpectrum.blocks_neg _ _ (S.rootDirections.neg hδ), spectrum,
      Path.Rays.graded_blocks _ _ _ hn]
    simpa only [complexList, Path.Rays.spectrum, WallSpectrum.standard, WallSpectrum.complex,
      WallSpectrum.dual, WallBlock.dual, List.map_map, Function.comp_def, complexBlocks,
      complexModelAt, WallBlock.standard] using aux _ hneg

end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
