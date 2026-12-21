import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # Coordinate projections and finite approximation of Paley–Wiener families -/

noncomputable section
open scoped Classical NNReal

namespace Langlands.Endoscopy.Archimedean.PW
namespace Data

variable {I : Type*} (P : Data I)

/-- Zero the coordinates outside `s`, allowing different parameter dimensions. -/
def cut (s : Set I) : P.Family →ₗ[ℂ] P.Family where
  toFun f i := if i ∈ s then f i else 0
  map_add' f g := by funext i; by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c f := by funext i; by_cases hi : i ∈ s <;> simp [hi]

theorem cut_apply (s : Set I) (f : P.Family) (i : I) :
    P.cut s f i = if i ∈ s then f i else 0 := rfl

theorem full_cut (s : Set I) {r : ℝ} {f : P.Family} (hf : P.Full r f) :
    P.Full r (P.cut s f) := by
  constructor
  · intro i
    rw [cut_apply]
    split
    · exact hf.1 i
    · exact differentiable_const _
  · intro N
    obtain ⟨C,hC,hfC⟩ := hf.2 N
    refine ⟨C,hC,fun i w => ?_⟩
    rw [cut_apply]
    split
    · exact hfC i w
    · simpa using hC

/-- Projection preserving the fixed radius. -/
def projectStage (s : Set I) (r : Radius) : P.Stage r →ₗ[ℂ] P.Stage r :=
  ((P.cut s).comp (P.readStage r)).codRestrict (P.stage r) (fun f => P.full_cut s (P.readStage_full f))

theorem readStage_projectStage (s : Set I) (r : Radius) (f : P.Stage r) (i : I) :
    P.readStage r (P.projectStage s r f) i = if i ∈ s then P.readStage r f i else 0 := rfl

theorem seminorm_projectStage_le (s : Set I) (r : Radius) (N : ℕ) (f : P.Stage r) :
    P.seminorms r Set.univ N (P.projectStage s r f) ≤ P.seminorms r Set.univ N f := by
  apply P.seminorm_le _ _ _ _ (apply_nonneg _ _)
  rintro ⟨i,w⟩ h
  rw [pointSeminorm_apply, readStage_projectStage]
  split
  · exact P.point_le r Set.univ N ⟨i,w⟩ h f
  · simp

theorem continuous_projectStage (s : Set I) (r : Radius) : Continuous (P.projectStage s r) := by
  apply WithSeminorms.continuous_of_isBounded (P.withSeminorms r) (P.withSeminorms r)
  intro N
  refine ⟨{N}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]
  exact P.seminorm_projectStage_le s r N

/-- Continuous projection onto the family of coordinates in `s`. -/
def project (s : Set I) : P.Space →L[ℂ] P.Space := by
  have hm : ∀ f : P.Space, P.cut s (P.read f) ∈ P.space := by
    intro f
    obtain ⟨r,hr⟩ := (show ↥P.space from f).property
    exact ⟨r, P.full_cut s hr⟩
  let L : P.Space →ₗ[ℂ] P.Space := ((P.cut s).comp P.read).codRestrict P.space hm
  exact ⟨L, (P.continuous_iff L).2 fun r =>
    (P.continuous_incl r).comp (P.continuous_projectStage s r)⟩

theorem read_project (s : Set I) (f : P.Space) (i : I) :
    P.read (P.project s f) i = if i ∈ s then P.read f i else 0 := rfl

theorem read_project_of_mem {s : Set I} {i : I} (h : i ∈ s) (f : P.Space) :
    P.read (P.project s f) i = P.read f i := by simp [read_project, h]

theorem read_project_of_notMem {s : Set I} {i : I} (h : i ∉ s) (f : P.Space) :
    P.read (P.project s f) i = 0 := by simp [read_project, h]

theorem read_injective : Function.Injective P.read := Subtype.val_injective

/-- Families supported in the specified set of indices. -/
def supported (s : Set I) : Submodule ℂ P.Space where
  carrier := {f | ∀ i ∉ s, P.read f i = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro i hi
    rw [map_add, Pi.add_apply, hf i hi, hg i hi, add_zero]
  smul_mem' c f hf := by
    intro i hi
    rw [map_smul, Pi.smul_apply, hf i hi, smul_zero]

theorem mem_supported {s : Set I} {f : P.Space} :
    f ∈ P.supported s ↔ ∀ i ∉ s, P.read f i = 0 := Iff.rfl

theorem project_mem_supported (s : Set I) (f : P.Space) : P.project s f ∈ P.supported s :=
  fun _ hi => P.read_project_of_notMem hi f

theorem project_eq_self {s : Set I} {f : P.Space} (hf : f ∈ P.supported s) :
    P.project s f = f := by
  apply P.read_injective
  funext i
  by_cases h : i ∈ s
  · exact P.read_project_of_mem h f
  · exact (P.read_project_of_notMem h f).trans (hf i h).symm

/-- Every bounded set of sizes indexes only finitely many coordinates. -/
def FiniteSublevels : Prop := ∀ R : ℝ, Set.Finite {i | (P.size i : ℝ) ≤ R}

end Data

/-- Splitting by a subset of the basis, with unconditional finite approximation
when the size has finite sublevel sets, as in MW IV.2.2. -/
def PaleyWienerProjectionStatement : Prop :=
  ∀ {I : Type*} (P : Data I) (s : Set I),
    IsClosed (P.supported s : Set P.Space) ∧ IsCompl (P.supported s) (P.supported sᶜ) ∧
    (∀ f, P.project s f + P.project sᶜ f = f) ∧
    (P.FiniteSublevels →
      (∀ f, HasSum (fun i => P.project {i} f) f) ∧
      ∀ T : Submodule ℂ P.Space, IsClosed (T : Set P.Space) →
        (∀ i ∈ s, P.supported {i} ≤ T) → P.supported s ≤ T)

end Langlands.Endoscopy.Archimedean.PW
