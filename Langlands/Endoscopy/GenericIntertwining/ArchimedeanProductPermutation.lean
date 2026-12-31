import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviPermutation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLProduct

/-! # Signed changes between general linear product charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive HilbertRepresentation
open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter ArchimedeanGLFactor
open ComplexClassical
open scoped _root_.Matrix _root_.Matrix.Norms.Operator

universe w

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ι → ℕ} {n : κ → ℕ}
  (p : ι ≃ κ) (h : m = n ∘ p) {F : Type} [RCLike F]
  {M N : Type} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
  (e : (∀ i, GL (Fin (m i)) F) ≃ₜ* M) (f : (∀ j, GL (Fin (n j)) F) ≃ₜ* N)
  (D : ∀ j, BlockChange F (n j))

/-- Write the widths of the source chart in terms of the target widths. -/
def productSource : (∀ i, GL (Fin (n (p i))) F) ≃ₜ* M :=
  Eq.mp (congrArg (fun l : ι → ℕ => (∀ i, GL (Fin (l i)) F) ≃ₜ* M) h) e

set_option backward.isDefEq.respectTransparency false in
/-- The substitution on the groups for a product with no residual factor. -/
def productSubstitution : N →ₜ* M where
  toFun g := productSource p h e (fun i => (D (p i)).α (f.symm g (p i)))
  map_one' := by
    rw [map_one f.symm, ← map_one (productSource p h e)]
    exact congrArg (productSource p h e) (funext fun i => map_one (D (p i)).α)
  map_mul' g k := by
    rw [map_mul f.symm, ← map_mul (productSource p h e)]
    exact congrArg (productSource p h e) (funext fun i => map_mul (D (p i)).α _ _)
  continuous_toFun := (productSource p h e).continuous.comp (continuous_pi fun i =>
    (D (p i)).smooth.continuous.comp ((continuous_apply (p i)).comp f.symm.continuous))

set_option backward.isDefEq.respectTransparency false in
/-- Product of the target characters. -/
def productTwist : N →ₜ* ℂ where
  toFun g := ∏ j, (D j).χ (f.symm g j)
  map_one' := by simp
  map_mul' g k := by simp only [map_mul, Pi.mul_apply, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun j _ =>
    (D j).smoothχ.continuous.comp ((continuous_apply j).comp f.symm.continuous)

/-- Transport the action on the original Hilbert space. -/
def permuteProduct (π : HilbertRepresentation.{0,w} M) : HilbertRepresentation.{0,w} N :=
  pullbackWithCharacter π (productSubstitution p h e f D) (productTwist f D)

theorem permuteProduct_action (π : HilbertRepresentation.{0,w} M)
    (b : ∀ j, GL (Fin (n j)) F) (y : π.Space) :
    (permuteProduct p h e f D π).action (f b) y =
      (∏ i, (D (p i)).χ (b (p i))) •
        π.action (productSource p h e (fun i => (D (p i)).α (b (p i)))) y := by
  change (∏ j, (D j).χ (f.symm (f b) j)) •
    π.action (productSource p h e (fun i => (D (p i)).α (f.symm (f b) (p i)))) y = _
  rw [f.symm_apply_apply, p.prod_comp (fun j => (D j).χ (b j))]

variable {e} {π : HilbertRepresentation.{0,w} M}

theorem IsProductModel.permute {τ : ∀ i, HilbertRepresentation.{0,w} (GL (Fin (m i)) F)}
    (hB : IsProductModel e π τ) :
    IsProductModel f (permuteProduct p h e f D π) (fun j => (D j).change
      (permuteBlocks p h (fun d => HilbertRepresentation.{0,w} (GL (Fin d) F)) τ j)) := by
  subst m
  let τ' := permuteBlocks p (n := n) rfl
    (fun d => HilbertRepresentation.{0,w} (GL (Fin d) F)) τ
  have he : τ = fun i => τ' (p i) := by
    funext i
    unfold τ'
    rw [permuteBlocks_apply]
    rfl
  rw [he] at hB
  obtain ⟨R⟩ := hB
  refine ⟨R.changeFactors (π' := (permuteProduct p rfl e f D π).restrictHom
      f.toMonoidHom f.continuous) (τ' := fun j => (D j).change (τ' j)) p
    (fun i => LinearIsometryEquiv.refl ℂ (τ' (p i)).Space)
    (fun i => (D (p i)).α) (fun i => (D (p i)).χ) (LinearIsometryEquiv.refl ℂ π.Space)
    ?_ (fun _ _ _ => rfl)⟩
  exact permuteProduct_action p rfl e f D π

theorem IsRealProductParameter.permute
    {eR : (∀ i, GL (Fin (m i)) ℝ) ≃ₜ* M} (fR : (∀ j, GL (Fin (n j)) ℝ) ≃ₜ* N)
    (dual : κ → Bool) (t : κ → ℝ) {φ : ∀ i, LRep .archimedean RealWeil (m i)}
    (hφ : IsRealProductParameter eR π φ) :
    ∃ φ', IsRealProductParameter fR (permuteProduct p h eR fR
        (fun j => realSigned (n j) (dual j) (t j)) π) φ' ∧
      RealLevi.IsSignedImage p h dual t φ φ' := by
  obtain ⟨τ, hB, hτ⟩ := hφ
  have hr := permuteBlocks_rel p h
    (T := fun d => HilbertRepresentation.{0,w} (GL (Fin d) ℝ))
    (U := LRep .archimedean RealWeil)
    (fun d ρ ξ => IsIrreducibleUnitaryTempered (glReal d) ρ ∧ IsRealMatrixParameter ρ ξ)
    (x := τ) (y := φ) hτ
  have hs := fun j => (hr j).2.signed (hr j).1 (dual j) (t j)
  choose ψ hψ he using fun j => (hs j).2
  exact ⟨ψ, ⟨_, hB.permute p h fR (fun j => realSigned (n j) (dual j) (t j)),
    fun j => ⟨(hs j).1, hψ j⟩⟩, he⟩

theorem IsComplexProductParameter.permute
    {eC : (∀ i, GL (Fin (m i)) ℂ) ≃ₜ* M} (fC : (∀ j, GL (Fin (n j)) ℂ) ≃ₜ* N)
    (conj dual : κ → Bool) (t : κ → ℝ) {χ : ∀ i, TorusCharacter (m i)}
    (hχ : IsComplexProductParameter eC π χ) :
    IsComplexProductParameter fC (permuteProduct p h eC fC
      (fun j => complexSigned (n j) (conj j) (dual j) (t j)) π)
      (permuteCharacters p h conj dual t χ) := by
  obtain ⟨τ, hB, hτ⟩ := hχ
  have hr := permuteBlocks_rel p h
    (T := fun d => HilbertRepresentation.{0,w} (GL (Fin d) ℂ)) (U := TorusCharacter)
    (fun d ρ ξ => IsIrreducibleUnitaryTempered (glComplex d) ρ ∧ IsGLCharacterParameter ρ ξ)
    (x := τ) (y := χ) hτ
  exact ⟨_, hB.permute p h fC (fun j => complexSigned (n j) (conj j) (dual j) (t j)),
    fun j => complexSigned_parameter (hr j).2 (hr j).1 (conj j) (dual j) (t j)⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
