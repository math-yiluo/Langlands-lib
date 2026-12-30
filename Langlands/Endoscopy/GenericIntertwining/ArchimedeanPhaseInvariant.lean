import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLocalCharts

/-! # Independence of split integral data from circle orientations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  ArchimedeanFactors WeylLift WeylLift.CompactLabel PhaseCoordinate Module
open scoped NNReal
open private complex_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactGrades

universe u v b

private theorem epsilon_inverse (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (d : ComplexCharacterData)
    (hd : d.exponent = 0) (z : ℂ) :
    d.inverse.epsilon (realToComplex a) c hc z = d.epsilon (realToComplex a) c hc z := by
  have ha : ((realToComplex a : ℂ) / (‖(realToComplex a : ℂ)‖ : ℂ))⁻¹ =
      (realToComplex a : ℂ) / (‖(realToComplex a : ℂ)‖ : ℂ) := by
    change (((a : ℝ) : ℂ) / (‖((a : ℝ) : ℂ)‖ : ℂ))⁻¹ =
      ((a : ℝ) : ℂ) / (‖((a : ℝ) : ℂ)‖ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne a.ne_zero with h | h
    · rw [abs_of_neg h, Complex.ofReal_neg, div_neg, div_self (Complex.ofReal_ne_zero.mpr a.ne_zero)]
      simp
    · rw [abs_of_pos h, div_self (Complex.ofReal_ne_zero.mpr a.ne_zero), inv_one]
  apply Units.ext
  rw [ComplexCharacterData.coe_epsilon,ComplexCharacterData.coe_epsilon,d.inverse.character_eq,d.character_eq]
  simp only [show d.inverse.weight = -d.weight from rfl, show d.inverse.exponent = -d.exponent from rfl,
    hd,neg_zero, Int.natAbs_neg,zpow_neg,← inv_zpow,ha]

private theorem pinned_inverse (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (d : ComplexCharacterData)
    (hd : d.exponent = 0) (z : ℂ) :
    let L : WallSpectrum := ⟨[(1, .complex (realToComplex a) c hc
      (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩
    L.dual.pinned z = L.pinned z := by
  have hi : d.inverse.exponent = 0 := by change -d.exponent = 0; rw [hd,neg_zero]
  have hL := complex_eq hi hd (by change (-d.weight).natAbs = _; rw [Int.natAbs_neg])
  change WallSpectrum.pinned ⟨[(1,.complex (realToComplex a) c hc
    (ComplexBlocks.singleCharacter d.inverse (by simp [hi])))]⟩ z =
    WallSpectrum.pinned ⟨[(1,.complex (realToComplex a) c hc
    (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩ z
  rw [WallSpectrum.pinned_single,WallSpectrum.pinned_single, GradedFactor.inverseArthur,
    GradedFactor.inverseArthur]
  change (((ComplexBlocks.singleCharacter d.inverse (by simp [hi])).factor.L.denominator (1+z)) /
    ((complexEpsilon [d.inverse] (realToComplex a) c hc z : ℂ) *
    (ComplexBlocks.singleCharacter d.inverse (by simp [hi])).factor.L.denominator z))⁻¹ =
    (((ComplexBlocks.singleCharacter d (by simp [hd])).factor.L.denominator (1+z)) /
    ((complexEpsilon [d] (realToComplex a) c hc z : ℂ) *
    (ComplexBlocks.singleCharacter d (by simp [hd])).factor.L.denominator z))⁻¹
  rw [hL,complexEpsilon_singleton,complexEpsilon_singleton,epsilon_inverse a c hc d hd z]

variable {M : Type v} [Group M] [TopologicalSpace M] {ρ : HilbertRepresentation.{v,b} M}
  {a : ℝˣ}

theorem PhaseCoordinate.Weight.pinned_dual {g : PhaseCoordinate M} {L : WallSpectrum}
    (h : Weight ρ g L) (ha : g.Over a) (hn : Nontrivial ρ.Space) (z : ℂ) : L.dual.pinned z = L.pinned z := by
  have hi := h.opposite
  cases h with
  | @real g r c hc d hd e =>
    have hr : (PhaseCoordinate.real g r c hc).opposite = .real g r c hc := by
      simp only [PhaseCoordinate.opposite]
      congr 1
      funext x hx
      have he : x⁻¹ = x := by
        apply Units.ext
        rw [Units.val_inv_eq_inv_val]
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (show |(x : ℝ)| = 1 from hx) with h | h <;> simp [h]
      exact congrArg (fun x : {x : ℝˣ // ‖(x : ℝ)‖ = 1} => g x.1 x.2)
        (show (⟨x⁻¹,by rw [Units.val_inv_eq_inv_val,norm_inv,hx,inv_one]⟩ : {x : ℝˣ // ‖(x : ℝ)‖ = 1}) =
          ⟨x,hx⟩ from Subtype.ext he)
    rw [hr] at hi
    rw [hi.unique (.real d hd e) hn]
  | @complex g r c hc d hd e =>
    change r = realToComplex a at ha
    subst r
    exact pinned_inverse a c hc d hd z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {α : Dual ℝ S.splitPart} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {D E : RootSpectrum S}

namespace RootSpectrum

/-- Each oriented root has its intrinsic phase, axis and observed compact weight.
There is no condition outside the root set. -/
def Detected (D : RootSpectrum S) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) (a : ℝˣ) : Prop :=
  ∀ α ∈ S.rootDirections.roots, ∃ g, RayPhase S a α g (D.axis α) ∧ Weight σ g (D.blocks α)

namespace Detected

variable (h : D.Detected σ a) (k : E.Detected σ a) (hn : Nontrivial σ.Space)

include h in
theorem realTrace (j : CompactLabel S) : D.RealTrace a (groundScale a) (groundScale_pos a) j := by
  intro α hα
  have ha := ((labeling S).chamber (baseLabel S)).subset (((labeling S).mem_crossings _ _).mp hα).1
  obtain ⟨_,p,w⟩ := h α ha
  exact (w.realTrace_iff p.measure a).mpr p.ground

include h k hn

theorem compare (ha : α ∈ S.rootDirections.roots) : D.axis α = E.axis α ∧
    (D.blocks α = E.blocks α ∨ D.blocks α = (E.blocks α).dual) := by
  obtain ⟨_,p,w⟩ := h α ha
  obtain ⟨_,q,v⟩ := k α ha
  refine ⟨p.axis.unique q.axis,?_⟩
  rcases p.images.compare q.images p.ground q.ground p.measure q.measure with e|e
  · rw [e] at w
    exact .inl (w.unique v hn)
  · rw [e] at w
    exact .inr (w.unique v.opposite hn)

theorem groundProduct_eq (j : CompactLabel S) :
    D.groundProduct a (groundScale a) (groundScale_pos a) j =
    E.groundProduct a (groundScale a) (groundScale_pos a) j := by
  rw [(h.realTrace j).groundProduct_eq,(k.realTrace j).groundProduct_eq]
  funext t
  apply Finset.prod_congr rfl
  intro α hα
  have ha := ((labeling S).chamber (baseLabel S)).subset (((labeling S).mem_crossings _ _).mp hα).1
  obtain ⟨he,hb⟩ := h.compare k hn ha
  obtain ⟨_,q,v⟩ := k α ha
  unfold pinnedFactor
  rw [he]
  rcases hb with e | e
  · rw [e]
  · rw [e,v.pinned_dual q.ground hn]

theorem volumeScale_eq (B : RootBases S) (r : ℝ≥0) (ha : α ∈ S.rootDirections.roots) :
    D.volumeScale B r α = E.volumeScale B r α := by
  obtain ⟨_,q,v⟩ := k α ha
  unfold volumeScale
  rcases (h.compare k hn ha).2 with e | e
  · rw [e]
  · rw [e]
    generalize E.blocks α = L at v ⊢
    cases v <;> rfl

theorem lineDilation_eq (B : RootBases S) (r : ℝ≥0) :
    D.lineDilation B r = E.lineDilation B r := by
  classical
  have eq (β : Dual ℝ S.splitPart) :
      (if β ∈ (labeling S).pos (baseLabel S) then
         (D.blocks β).unitDilation (D.volumeScale B r β) else 1) =
      (if β ∈ (labeling S).pos (baseLabel S) then
         (E.blocks β).unitDilation (E.volumeScale B r β) else 1) := by
    split
    next hb =>
      have ha := ((labeling S).chamber (baseLabel S)).subset hb
      obtain ⟨_,q,v⟩ := k β ha
      rw [h.volumeScale_eq k hn B r ha]
      rcases (h.compare k hn ha).2 with e | e
      · rw [e]
      · rw [e]
        generalize E.blocks β = L at v ⊢
        cases v <;> rfl
    next => rfl
  funext β
  exact congrArg₂ (· * ·) (eq β) (eq (-β))

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

theorem splitMeasure_eq (j : CompactLabel S) : D.splitMeasure j = E.splitMeasure j := by
  unfold splitMeasure unitMeasure unitBases
  rw [h.lineDilation_eq k hn]

end Detected
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
