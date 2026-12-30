import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLSigned
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviChange

/-! # Width-preserving permutations of labelled Levi parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter
open ArchimedeanGLFactor ComplexClassical
open scoped _root_.Matrix _root_.Matrix.Norms.Operator

universe u v w

variable {ι κ : Type} {m : ι → ℕ} {n : κ → ℕ} (p : ι ≃ κ) (h : m = n ∘ p)

/-- Move a family of blocks to the target indexing, identifying equal widths. -/
def permuteBlocks (T : ℕ → Type u) : (∀ i, T (m i)) ≃ (∀ j, T (n j)) :=
  p.piCongr fun i => Equiv.cast (congrArg T (congrFun h i))

theorem permuteBlocks_apply (T : ℕ → Type u) (x : ∀ i, T (m i)) (i : ι) :
    permuteBlocks p h T x (p i) = Equiv.cast (congrArg T (congrFun h i)) (x i) :=
  Equiv.piCongr_apply_apply _ _ _ _

theorem permuteBlocks_rel {T : ℕ → Type u} {U : ℕ → Type v}
    (R : ∀ d, T d → U d → Prop) {x : ∀ i, T (m i)} {y : ∀ i, U (m i)}
    (hr : ∀ i, R (m i) (x i) (y i)) (j : κ) :
    R (n j) (permuteBlocks p h T x j) (permuteBlocks p h U y j) := by
  subst m
  obtain ⟨i, rfl⟩ := p.surjective j
  rw [permuteBlocks_apply, permuteBlocks_apply]
  exact hr i

variable [Fintype ι] [Fintype κ] {F : Type} [RCLike F]
  {H J M N : Type} [Group H] [Group J] [Group M] [Group N]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace M] [TopologicalSpace N]
  (e : ((∀ i, GL (Fin (m i)) F) × H) ≃ₜ* M)
  (f : ((∀ j, GL (Fin (n j)) F) × J) ≃ₜ* N)

/-- Read the source chart with its widths written in target labels. -/
def sourceChart : ((∀ i, GL (Fin (n (p i))) F) × H) ≃ₜ* M :=
  Eq.mp (congrArg (fun l : ι → ℕ => ((∀ i, GL (Fin (l i)) F) × H) ≃ₜ* M) h) e

variable (D : ∀ j, BlockChange F (n j)) (β : J →ₜ* H) (η : J →ₜ* ℂ)

/-- Change the Levi action on the original space, with the GL operations and
the residual pullback and character expressed in target coordinates. -/
def permuteLevi (π : HilbertRepresentation.{0,w} M) : HilbertRepresentation.{0,w} N :=
  changeLevi p (sourceChart p h e) f D β η π

omit [Fintype κ] in
theorem permuteLevi_action (π : HilbertRepresentation.{0,w} M)
    (b : ∀ j, GL (Fin (n j)) F) (r : J) (y : π.Space) :
    (permuteLevi p h e f D β η π).action (f (b,r)) y =
      (η r * ∏ i, (D (p i)).χ (b (p i))) •
        π.action (sourceChart p h e (fun i => (D (p i)).α (b (p i)), β r)) y :=
  changeLevi_action _ _ _ _ _ _ π b r y

variable {e}
  {π : HilbertRepresentation.{0,w} M} {σ : HilbertRepresentation.{0,w} H}
  {σ' : HilbertRepresentation.{0,w} J}
  (V : σ'.Space ≃ₗᵢ[ℂ] σ.Space)
  (hV : ∀ r y, V (σ'.action r y) = η r • σ.action (β r) (V y))

include hV in
theorem IsHilbertBlockModel.permute
    {τ : ∀ i, HilbertRepresentation.{0,w} (GL (Fin (m i)) F)}
    (hB : IsHilbertBlockModel _ _ e π τ σ) :
    IsHilbertBlockModel _ _ f (permuteLevi p h e f D β η π)
      (fun j => (D j).change
        (permuteBlocks p h (fun d => HilbertRepresentation.{0,w} (GL (Fin d) F)) τ j)) σ' := by
  subst m
  let τ' := permuteBlocks p (n := n) rfl
    (fun d => HilbertRepresentation.{0,w} (GL (Fin d) F)) τ
  have he : τ = fun i => τ' (p i) := by
    funext i
    unfold τ'
    rw [permuteBlocks_apply]
    rfl
  rw [he] at hB
  refine hB.change p (fun i => (D (p i)).α) β (fun i => (D (p i)).χ) η
    (LinearIsometryEquiv.refl ℂ π.Space)
    (fun i => LinearIsometryEquiv.refl ℂ (τ' (p i)).Space) V ?_ (fun _ _ _ => rfl) hV
  exact permuteLevi_action p rfl e f D β η π

section Real

variable {eR : ((∀ i, GL (Fin (m i)) ℝ) × H) ≃ₜ* M}
  (fR : ((∀ j, GL (Fin (n j)) ℝ) × J) ≃ₜ* N)
  (dual : κ → Bool) (t : κ → ℝ)

include hV in
theorem IsHilbertBlockModel.permuteReal
    {τ : ∀ i, HilbertRepresentation.{0,w} (GL (Fin (m i)) ℝ)}
    {φ : ∀ i, LRep .archimedean RealWeil (m i)}
    (hB : IsHilbertBlockModel _ _ eR π τ σ)
    (hφ : ∀ i, IsIrreducibleUnitaryTempered (glReal (m i)) (τ i) ∧
      IsRealMatrixParameter (τ i) (φ i)) :
    ∃ (τ' : ∀ j, HilbertRepresentation.{0,w} (GL (Fin (n j)) ℝ))
      (φ' : ∀ j, LRep .archimedean RealWeil (n j)),
      IsHilbertBlockModel _ _ fR (permuteLevi p h eR fR
        (fun j => realSigned (n j) (dual j) (t j)) β η π) τ' σ' ∧
      (∀ j, IsIrreducibleUnitaryTempered (glReal (n j)) (τ' j) ∧
        IsRealMatrixParameter (τ' j) (φ' j)) ∧
      ∀ j g, ((φ' j).val g).val =
        let A := (permuteBlocks p h (LRep .archimedean RealWeil) φ j).val g
        realWeilPower (t j * Complex.I) g • (if dual j then (A⁻¹).valᵀ else A.val) := by
  have hr := permuteBlocks_rel p h
    (T := fun d => HilbertRepresentation.{0,w} (GL (Fin d) ℝ))
    (U := LRep .archimedean RealWeil)
    (fun d τ φ => IsIrreducibleUnitaryTempered (glReal d) τ ∧ IsRealMatrixParameter τ φ)
    (x := τ) (y := φ) hφ
  have hs := fun j => (hr j).2.signed (hr j).1 (dual j) (t j)
  choose ψ hψ he using fun j => (hs j).2
  exact ⟨_, ψ, hB.permute p h fR (fun j => realSigned (n j) (dual j) (t j)) β η V hV,
    fun j => ⟨(hs j).1, hψ j⟩, he⟩

end Real

section Complex

variable {eC : ((∀ i, GL (Fin (m i)) ℂ) × H) ≃ₜ* M}
  (fC : ((∀ j, GL (Fin (n j)) ℂ) × J) ≃ₜ* N)
  (conj dual : κ → Bool) (t : κ → ℝ)

include hV in
theorem IsHilbertBlockModel.permuteComplex
    {τ : ∀ i, HilbertRepresentation.{0,w} (GL (Fin (m i)) ℂ)}
    {χ : ∀ i, TorusCharacter (m i)}
    (hB : IsHilbertBlockModel _ _ eC π τ σ)
    (hχ : ∀ i, IsIrreducibleUnitaryTempered (glComplex (m i)) (τ i) ∧
      IsGLCharacterParameter (τ i) (χ i)) :
    ∃ τ', IsHilbertBlockModel _ _ fC (permuteLevi p h eC fC
        (fun j => complexSigned (n j) (conj j) (dual j) (t j)) β η π) τ' σ' ∧
      ∀ j, IsIrreducibleUnitaryTempered (glComplex (n j)) (τ' j) ∧
        IsGLCharacterParameter (τ' j)
          (signedCharacters (permuteBlocks p h TorusCharacter χ j) (conj j) (dual j) (t j)) := by
  have hr := permuteBlocks_rel p h
    (T := fun d => HilbertRepresentation.{0,w} (GL (Fin d) ℂ)) (U := TorusCharacter)
    (fun d τ χ => IsIrreducibleUnitaryTempered (glComplex d) τ ∧ IsGLCharacterParameter τ χ)
    (x := τ) (y := χ) hχ
  exact ⟨_, hB.permute p h fC (fun j => complexSigned (n j) (conj j) (dual j) (t j)) β η V hV,
    fun j => complexSigned_parameter (hr j).2 (hr j).1 (conj j) (dual j) (t j)⟩

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
