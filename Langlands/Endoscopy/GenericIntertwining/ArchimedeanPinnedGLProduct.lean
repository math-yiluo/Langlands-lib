import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductPermutation

/-! # Parameters of the pinned pullback on a GL product chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.PinnedBlocks

open Langlands.RealReductive HilbertRepresentation Langlands.Weil.Archimedean
open Langlands.Endoscopy.Parameter ArchimedeanGLFactor ComplexClassical ClassicalTits
open EvenOrthogonal (Cuts)
open scoped _root_.Matrix Classical

universe w

variable {M N : Type} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
  {F : Type} [RCLike F]

private theorem product_read {ι κ : Type} {a : ι → ℕ} {b : κ → ℕ} (p : ι ≃ κ)
    (h : a = b ∘ p) (e : (∀ i, GL (Fin (a i)) F) ≃ₜ* M) (x : ∀ i, GL (Fin (a i)) F) :
    productSource p h e (fun i => permuteBlocks p h (fun k => GeneralLinear k F) x (p i)) =
      e x := by
  subst a
  change e _ = _
  apply congrArg e
  exact funext fun i => permuteBlocks_apply p rfl (fun k => GeneralLinear k F) x i

private theorem transfer {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] {e : (∀ i, A i) ≃ₜ* M}
    {π π' : HilbertRepresentation.{0,w} M} {τ : ∀ i, HilbertRepresentation.{0,w} (A i)}
    (h : IsProductModel e π τ) (T : π.Space ≃ₗᵢ[ℂ] π'.Space)
    (hT : ∀ g x, T (π.action g x) = π'.action g (T x)) : IsProductModel e π' τ := by
  obtain ⟨R⟩ := h
  refine ⟨R.changeFactors (π' := π'.restrictHom e.toMonoidHom e.continuous) (τ' := τ)
    (Equiv.refl ι) (fun i => LinearIsometryEquiv.refl ℂ (τ i).Space)
    (fun _ => id) (fun _ _ => 1) T ?_ (fun _ _ _ => (one_smul ℂ _).symm)⟩
  intro g y
  simp only [Finset.prod_const_one, one_smul]
  exact (hT (e g) y).symm

variable {n : ℕ} {c d : Cuts n} (B : BlockMap c d)
  (e : c.Blocks F ≃ₜ* M) (f : d.Blocks F ≃ₜ* N)
  (D : ∀ j : d.ends, BlockChange F (d.width j)) (γ : N →ₜ* M)

/-- Source Levi element implementing the change from the coordinate substitution
    to the pinned product pullback. -/
def productPin : M :=
  productSource (forward B) (widths B) e (fun i => pin B F (forward B i))

theorem product_isometry (hD : Unpins B (1 : F ≃ₐ[F] F) (one_mul 1) D)
    (hγ : ∀ x, γ (f (B.act (1 : F ≃ₐ[F] F) (one_mul 1) x)) = e x) (π : HilbertRepresentation.{0,w} M) (hu : π.IsUnitary) :
    ∃ T : (permuteProduct (forward B) (widths B) e f D π).Space ≃ₗᵢ[ℂ]
        (pullbackWithCharacter π γ (productTwist f D)).Space,
      ∀ g v, T ((permuteProduct (forward B) (widths B) e f D π).action g v) =
        (pullbackWithCharacter π γ (productTwist f D)).action g (T v) := by
  let E := productSource (forward B) (widths B) e
  let z := fun i => pin B F (forward B i)
  refine inner_pullback π hu (productSubstitution (forward B) (widths B) e f D) γ
    (productTwist f D) (productPin B e) ?_
  intro g
  obtain ⟨b,rfl⟩ := f.surjective g
  obtain ⟨x,rfl⟩ := act_surjective B (1 : F ≃ₐ[F] F) (one_mul 1) b
  rw [hγ, ← product_read (forward B) (widths B) e x]
  change E z * E (fun i => (D (forward B i)).α
      (f.symm (f (B.act (1 : F ≃ₐ[F] F) (one_mul 1) x)) (forward B i))) = E _ * E z
  rw [f.symm_apply_apply, ← map_mul, ← map_mul]
  apply congrArg E
  funext i
  change pin B F (forward B i) * (D (forward B i)).α
    (B.act (1 : F ≃ₐ[F] F) (one_mul 1) x (forward B i)) =
    permuteBlocks (forward B) (widths B) (fun k => GeneralLinear k F) x (forward B i) * _
  rw [hD.act, read_eq, ← mul_assoc, mul_inv_cancel_left]

variable {B γ} {π : HilbertRepresentation.{0,w} M}

theorem PullsBackProduct.real {e : c.Blocks ℝ ≃ₜ* M} {f : d.Blocks ℝ ≃ₜ* N}
    (hγ : ∀ x, γ (f (B.act (1 : ℝ ≃ₐ[ℝ] ℝ) (one_mul 1) x)) = e x) (t : d.ends → ℝ) (hu : π.IsUnitary)
    {φ : ∀ i : c.ends, LRep .archimedean RealWeil (c.width i)}
    (hφ : IsRealProductParameter e π φ) :
    ∃ φ', IsRealProductParameter f (pullbackWithCharacter π γ (productTwist f
        (fun j => realSigned (d.width j) (negative B j) (t j)))) φ' ∧
      RealLevi.IsSignedImage (forward B) (widths B) (negative B) t φ φ' := by
  obtain ⟨φ',⟨τ,h,hτ⟩,hf⟩ := hφ.permute (forward B) (widths B) f (negative B) t
  obtain ⟨T,hT⟩ := product_isometry B e f _ γ (real_unpins B t) hγ π hu
  exact ⟨φ',⟨τ,transfer h T hT,hτ⟩,hf⟩

theorem PullsBackProduct.complex {e : c.Blocks ℂ ≃ₜ* M} {f : d.Blocks ℂ ≃ₜ* N}
    (hγ : ∀ x, γ (f (B.act (1 : ℂ ≃ₐ[ℂ] ℂ) (one_mul 1) x)) = e x) (t : d.ends → ℝ) (hu : π.IsUnitary)
    {χ : ∀ i : c.ends, TorusCharacter (c.width i)} (hχ : IsComplexProductParameter e π χ) :
    IsComplexProductParameter f (pullbackWithCharacter π γ (productTwist f
        (fun j => complexSigned (d.width j) false (negative B j) (t j))))
      (permuteCharacters (forward B) (widths B) (fun _ => false) (negative B) t χ) := by
  obtain ⟨τ,h,hτ⟩ := hχ.permute (forward B) (widths B) f (fun _ => false) (negative B) t
  obtain ⟨T,hT⟩ := product_isometry B e f _ γ (complex_unpins B t) hγ π hu
  exact ⟨τ,transfer h T hT,hτ⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.PinnedBlocks
