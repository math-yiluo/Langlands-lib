import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedBlocks

/-! # Unitary comparison with the pullback in pinned Levi coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.PinnedBlocks

open Langlands.RealReductive ArchimedeanGLFactor ClassicalTits EvenOrthogonal
open scoped _root_.Matrix Classical

universe w v

variable {M N H J : Type} [Group M] [Group N] [Group H] [Group J]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace H] [TopologicalSpace J]

/-- A fixed source conjugation gives an isometry of the two twisted pullbacks. -/
theorem inner_pullback (π : HilbertRepresentation.{0,w} M) (hu : π.IsUnitary)
    (a γ : N →ₜ* M) (χ : N →ₜ* ℂ) (k : M) (hk : ∀ g, k * a g = γ g * k) :
    ∃ T : (pullbackWithCharacter π a χ).Space ≃ₗᵢ[ℂ] (pullbackWithCharacter π γ χ).Space,
      ∀ g v, T ((pullbackWithCharacter π a χ).action g v) =
        (pullbackWithCharacter π γ χ).action g (T v) := by
  let T : π.Space ≃ₗᵢ[ℂ] π.Space := {
    toLinearEquiv := {
      toLinearMap := (π.action k).toLinearMap
      invFun := π.action k⁻¹
      left_inv := fun x => by
        change (π.action k⁻¹ * π.action k) x = x
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun x => by
        change (π.action k * π.action k⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]; rfl }
    norm_map' := fun x => by
      change ‖π.action k x‖ = ‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.action k x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hu] }
  refine ⟨T, fun g v => ?_⟩
  change π.action k (χ g • π.action (a g) v) = χ g • π.action (γ g) (π.action k v)
  rw [map_smul]
  exact congrArg (fun L : π.Space →L[ℂ] π.Space => χ g • L v)
    ((map_mul π.action k (a g)).symm.trans ((congrArg π.action (hk g)).trans
      (map_mul π.action (γ g) k)))

/-- A unitary equivalence of total actions carries the same tensor factors. -/
theorem model_of_isometry {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] {e : ((∀ i, A i) × H) ≃ₜ* M}
    {π π' : HilbertRepresentation.{0,w} M} {τ : ∀ i, HilbertRepresentation.{0,v} (A i)}
    {ρ : HilbertRepresentation.{0,v} H} (h : IsHilbertBlockModel A H e π τ ρ)
    (T : π.Space ≃ₗᵢ[ℂ] π'.Space) (hT : ∀ g x, T (π.action g x) = π'.action g (T x)) :
    IsHilbertBlockModel A H e π' τ ρ := by
  refine h.change (Equiv.refl _) (fun _ => id) id (fun _ _ => 1) (fun _ => 1) T
    (fun i => LinearIsometryEquiv.refl ℂ (τ i).Space) (LinearIsometryEquiv.refl ℂ ρ.Space)
    ?_ ?_ ?_
  · intro b r y
    simpa using (hT (e (b,r)) y).symm
  · intro i g y
    exact (one_smul ℂ _).symm
  · intro r y
    exact (one_smul ℂ _).symm

variable {F : Type} [RCLike F]

private theorem source_read {ι κ : Type} {a : ι → ℕ} {b : κ → ℕ} (p : ι ≃ κ)
    (h : a = b ∘ p) (e : ((∀ i, GL (Fin (a i)) F) × H) ≃ₜ* M)
    (x : ∀ i, GL (Fin (a i)) F) (r : H) :
    sourceChart p h e (fun i => permuteBlocks p h (fun k => GeneralLinear k F) x (p i), r) =
      e (x, r) := by
  subst a
  change e _ = _
  apply congrArg e
  exact Prod.ext (funext fun i => permuteBlocks_apply p rfl (fun k => GeneralLinear k F) x i) rfl

variable {n m : ℕ} {c : Cuts n} {d : Cuts m} (B : BlockMap c d)
  (e : (c.Blocks F × H) ≃ₜ* M) (f : (d.Blocks F × J) ≃ₜ* N)
  {K : Type} [Field K] [Algebra K F] (σ : F ≃ₐ[K] F) (hσ : σ * σ = 1)
  (D : ∀ j : d.ends, BlockChange F (d.width j)) (β : J →ₜ* H) (η : J →ₜ* ℂ)
  (γ : N →ₜ* M)

/-- Inverse action of a lift in the two charts, with residual pullback `β`. -/
def PullsBack : Prop := ∀ (x : c.Blocks F) (r : J),
  γ (f (B.act σ hσ x, r)) = e (x, β r)

/-- The target character of the permutation transport. -/
def character : N →ₜ* ℂ := blockCharacter (forward B) f D η

theorem pinned_isometry (hD : Unpins B σ hσ D) (hγ : PullsBack B e f σ hσ β γ)
    (π : HilbertRepresentation.{0,w} M) (hu : π.IsUnitary) :
    ∃ T : (permuteLevi (forward B) (widths B) e f D β η π).Space ≃ₗᵢ[ℂ]
        (pullbackWithCharacter π γ (character B f D η)).Space,
      ∀ g v, T ((permuteLevi (forward B) (widths B) e f D β η π).action g v) =
        (pullbackWithCharacter π γ (character B f D η)).action g (T v) := by
  let E := sourceChart (forward B) (widths B) e
  let z := fun i => pin B F (forward B i)
  refine inner_pullback π hu (blockSubstitution (forward B) E f D β) γ
    (character B f D η) (E (z, 1)) ?_
  intro g
  obtain ⟨⟨b, r⟩, rfl⟩ := f.surjective g
  obtain ⟨x, rfl⟩ := act_surjective B σ hσ b
  rw [hγ, ← source_read (forward B) (widths B) e x (β r)]
  change E (z, 1) * E (fun i => (D (forward B i)).α
      ((f.symm (f (B.act σ hσ x, r))).1 (forward B i)), β (f.symm (f (B.act σ hσ x, r))).2) =
    E _ * E (z, 1)
  rw [f.symm_apply_apply, ← map_mul, ← map_mul]
  apply congrArg E
  refine Prod.ext (funext fun i => ?_) ?_
  · change pin B F (forward B i) * (D (forward B i)).α (B.act σ hσ x (forward B i)) =
      permuteBlocks (forward B) (widths B) (fun k => GeneralLinear k F) x (forward B i) * _
    rw [hD.act, read_eq, ← mul_assoc, mul_inv_cancel_left]
  · exact (one_mul (β r)).trans (mul_one _).symm

theorem pinned_model (hD : Unpins B σ hσ D) (hγ : PullsBack B e f σ hσ β γ)
    {π : HilbertRepresentation.{0,w} M} (hu : π.IsUnitary)
    {τ : ∀ j : d.ends, HilbertRepresentation.{0,v} (GL (Fin (d.width j)) F)}
    {ρ : HilbertRepresentation.{0,v} J}
    (h : IsHilbertBlockModel _ _ f (permuteLevi (forward B) (widths B) e f D β η π) τ ρ) :
    IsHilbertBlockModel _ _ f (pullbackWithCharacter π γ (character B f D η)) τ ρ := by
  obtain ⟨T, hT⟩ := pinned_isometry B e f σ hσ D β η γ hD hγ π hu
  exact model_of_isometry h T hT

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.PinnedBlocks
