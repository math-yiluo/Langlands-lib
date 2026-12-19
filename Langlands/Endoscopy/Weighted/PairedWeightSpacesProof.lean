import Langlands.Endoscopy.Weighted.PairedWeightSpaces

/-! # Simultaneous transport of real Levi flats -/

noncomputable section

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : CommonAction ψ Γ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters A)

/-- The pulled-back root lines of the second Levi are the root lines of the first, so both
frames cut out the same geometric flat. -/
private theorem geometricFlat_eq (M : LeviPair ρ) :
    geometricFlat e M.first = geometricFlat (e.trans (realPush ψ)) M.second := by
  ext v
  change (∀ x ∈ A.roots M.first, e v x = 0) ↔
    ∀ y ∈ B.roots M.second, e v (ψ.pull y) = 0
  have hl := M.roots
  unfold CarriesLines at hl
  have iff_line (x : A.XQ) : e v x = 0 ↔ (ℚ ∙ x) ≤ LinearMap.ker (e v) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  constructor
  · intro h y hy
    have hm : ℚ ∙ ψ.pull y ∈ (fun x => ℚ ∙ x) '' A.roots M.first :=
      hl ▸ Set.mem_image_of_mem _ hy
    obtain ⟨x, hx, he⟩ := hm
    rw [iff_line, ← he]
    exact (iff_line _).mp (h x hx)
  · intro h x hx
    have hm : ℚ ∙ x ∈ (fun y => ℚ ∙ ψ.pull y) '' B.roots M.second :=
      hl.symm ▸ Set.mem_image_of_mem _ hx
    obtain ⟨y, hy, he⟩ := hm
    rw [iff_line, ← he]
    exact (iff_line _).mp (h y hy)

/-- Invariance is tested on pulled-back characters, where the two actions agree. -/
private theorem fixedFlat_eq (M : LeviPair ρ) :
    fixedFlat e ρ.first M.first = fixedFlat (e.trans (realPush ψ)) ρ.second M.second := by
  ext v
  change (v ∈ geometricFlat e M.first ∧ ∀ g x,
      e v ((ρ.first g).weightEquiv.baseChange ℤ ℚ _ _ x) = e v x) ↔
    (v ∈ geometricFlat (e.trans (realPush ψ)) M.second ∧ ∀ g x,
      e v (ψ.pull ((ρ.second g).weightEquiv.baseChange ℤ ℚ _ _ x)) = e v (ψ.pull x))
  rw [geometricFlat_eq ρ e M]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro g
  rw [ψ.pull.surjective.forall]
  simp only [(ρ.compat g).2.2.1]

/-- The relative flats agree as intersections with orthogonal complements in `V`. -/
private theorem relativeFlat_eq (M L : LeviPair ρ) :
    relativeFlat e ρ.first M.first L.first =
    relativeFlat (e.trans (realPush ψ)) ρ.second M.second L.second := by
  rw [relativeFlat, relativeFlat, fixedFlat_eq ρ e M, fixedFlat_eq ρ e L]

/-- The same Euclidean subspaces compute both sets of weight measures. -/
theorem pairedWeightSpaces.{i, g, v, yB, iA, xA, yA, iB, xB}
    {A : BasedDatum.{iA, xA, yA}} {B : BasedDatum.{iB, xB, yB}} {ψ : Isogeny A B}
    {Γ : Type g} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters A) : PairedWeightSpacesStatement.{i} ρ e := by
  refine ⟨fun _ _ => rfl, ?_, fun M => ⟨geometricFlat_eq ρ e M, fixedFlat_eq ρ e M,
    fun L => ⟨relativeFlat_eq ρ e M L, ?_, ?_⟩⟩⟩
  · intro x y
    change (A.pairing (ψ.pull x) y : ℝ) = _
    rw [ψ.transpose]
  · intro I _ y
    simp only [relativeFlat_eq ρ e M L, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_apply_apply]
  · intro P Q
    simp only [relativeFlat_eq ρ e M P, relativeFlat_eq ρ e M Q, relativeFlat_eq ρ e M L]

end Langlands.Endoscopy.Weighted
