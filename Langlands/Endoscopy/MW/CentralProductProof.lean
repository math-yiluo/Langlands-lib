import Langlands.Endoscopy.MW.CentralProduct
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The contracted product in an arbitrary origin chart -/

noncomputable section
namespace Langlands.Endoscopy.MW
universe u

namespace CentralProduct
variable {Z E H Γ : Type u} [Group Z] [Group H] [Group Γ]
  (B : TwistedSpace Z E) (ξ : Z →* Subgroup.center H)

private theorem displacement (e f : E) : B.left ((B.chart e).symm f) e = f :=
  (B.chart e).apply_symm_apply f

private theorem displacement_left (e f : E) (z : Z) :
    (B.chart e).symm (B.left z f) = z * (B.chart e).symm f := by
  apply (B.chart e).injective
  rw [Equiv.apply_symm_apply]
  change _ = B.left _ _
  rw [B.mul_left, displacement]

private theorem displacement_self (e : E) : (B.chart e).symm e = 1 := by
  apply (B.chart e).injective
  rw [Equiv.apply_symm_apply]
  exact (B.one_left e).symm

/-- Read the first coordinate after bringing the second coordinate to `e`. -/
def coordinate (e : E) : Space B ξ → H :=
  Quot.lift (fun p : H × E => p.1 * (ξ ((B.chart e).symm p.2)).val) (by
    rintro ⟨g, f⟩ ⟨h, f'⟩ ⟨z, hg, hf⟩
    change g = h * (ξ z).val at hg
    change f' = B.left z f at hf
    subst g f'
    simp only [displacement_left, map_mul, Subgroup.coe_mul, mul_assoc])

theorem coordinate_pair (e : E) (g : H) (f : E) :
    coordinate B ξ e (pair B ξ g f) = g * (ξ ((B.chart e).symm f)).val := rfl

theorem coordinate_self (e : E) (g : H) : coordinate B ξ e (pair B ξ g e) = g := by
  rw [coordinate_pair, displacement_self, map_one, Subgroup.coe_one, mul_one]

def chart (e : E) : H ≃ Space B ξ where
  toFun g := pair B ξ g e
  invFun := coordinate B ξ e
  left_inv := coordinate_self B ξ e
  right_inv := by
    refine Quot.ind ?_
    rintro ⟨g, f⟩
    exact Quot.sound ⟨(B.chart e).symm f, rfl, (displacement B e f).symm⟩

theorem pair_eq (g : H) (e : E) (h : H) (f : E) :
    pair B ξ g e = pair B ξ h f ↔ Balance B ξ (g, e) (h, f) := by
  constructor
  · intro he
    refine ⟨(B.chart e).symm f, ?_, (displacement B e f).symm⟩
    exact (coordinate_self B ξ e g).symm.trans (congrArg (coordinate B ξ e) he)
  · exact Quot.sound

/-- In one origin chart both actions are ordinary multiplication. -/
def spaceAt (e : E) : TwistedSpace H (Space B ξ) where
  nonempty := ⟨pair B ξ 1 e⟩
  left x p := chart B ξ e (x * (chart B ξ e).symm p)
  right p x := chart B ξ e ((chart B ξ e).symm p * x)
  one_left p := by simp
  right_one p := by simp
  mul_left x y p := by simp [mul_assoc]
  right_mul p x y := by simp [mul_assoc]
  commute x p y := by simp [mul_assoc]
  left_bijective p := (chart B ξ e).bijective.comp (Equiv.mulRight _).bijective
  right_bijective p := (chart B ξ e).bijective.comp (Equiv.mulLeft _).bijective

theorem multiplies (e : E) : Multiplies B ξ (spaceAt B ξ e) := by
  intro x g f
  constructor
  · apply (chart B ξ e).symm.injective
    change (chart B ξ e).symm (chart B ξ e (x * coordinate B ξ e (pair B ξ g f))) =
      coordinate B ξ e (pair B ξ (x * g) f)
    rw [Equiv.symm_apply_apply, coordinate_pair, coordinate_pair, mul_assoc]
  · apply (chart B ξ e).symm.injective
    change (chart B ξ e).symm (chart B ξ e (coordinate B ξ e (pair B ξ g f) * x)) =
      coordinate B ξ e (pair B ξ (g * x) f)
    rw [Equiv.symm_apply_apply, coordinate_pair, coordinate_pair, mul_assoc, mul_assoc,
      (Subgroup.mem_center_iff.mp (ξ ((B.chart e).symm f)).property x)]

variable {B ξ}

theorem inner {T : TwistedSpace H (Space B ξ)} (h : Multiplies B ξ T) (g : H) (e : E) :
    T.ad (pair B ξ g e) = MulAut.conj g := by
  ext x
  apply (T.left_bijective (pair B ξ g e)).injective
  change T.left (T.ad (pair B ξ g e) x) (pair B ξ g e) =
    T.left (g * x * g⁻¹) (pair B ξ g e)
  rw [← T.right_eq_left_ad, (h x g e).2, (h _ g e).1, inv_mul_cancel_right]

variable {ρ : Γ →* MulAut H} {A : Γ →* Equiv.Perm E} (h : Compatible B ξ ρ A)

def diagonal (h : Compatible B ξ ρ A) (σ : Γ) : Space B ξ → Space B ξ :=
  Quot.lift (fun p : H × E => pair B ξ (ρ σ p.1) (A σ p.2)) (by
    rintro p q ⟨z, hz, he⟩
    obtain ⟨w, hw, hw'⟩ := h σ z
    apply Quot.sound
    refine ⟨w, ?_, ?_⟩
    · change ρ σ p.1 = ρ σ q.1 * (ξ w).val
      rw [hz, map_mul, hw]
    · change A σ q.2 = B.left w (A σ p.2)
      rw [he, hw'])

theorem diagonal_pair (σ : Γ) (g : H) (e : E) :
    diagonal h σ (pair B ξ g e) = pair B ξ (ρ σ g) (A σ e) := rfl

theorem diagonal_one (p : Space B ξ) : diagonal h 1 p = p := by
  obtain ⟨e⟩ := B.nonempty
  obtain ⟨g, rfl⟩ := (chart B ξ e).surjective p
  change diagonal h 1 (pair B ξ g e) = pair B ξ g e
  rw [diagonal_pair, map_one, map_one]
  rfl

theorem diagonal_mul (σ τ : Γ) (p : Space B ξ) :
    diagonal h (σ * τ) p = diagonal h σ (diagonal h τ p) := by
  revert p
  refine Quot.ind ?_
  rintro ⟨g, e⟩
  change diagonal h _ (pair B ξ g e) = diagonal h σ (diagonal h τ (pair B ξ g e))
  rw [diagonal_pair, diagonal_pair, diagonal_pair, map_mul, map_mul]
  rfl

def action (h : Compatible B ξ ρ A) : Γ →* Equiv.Perm (Space B ξ) where
  toFun σ :=
    { toFun := diagonal h σ
      invFun := diagonal h σ⁻¹
      left_inv p := by rw [← diagonal_mul, inv_mul_cancel, diagonal_one]
      right_inv p := by rw [← diagonal_mul, mul_inv_cancel, diagonal_one] }
  map_one' := Equiv.ext (diagonal_one h)
  map_mul' σ τ := Equiv.ext (diagonal_mul h σ τ)

variable {D : Γ →* Equiv.Perm (Space B ξ)}

theorem respects {T : TwistedSpace H (Space B ξ)} (hT : Multiplies B ξ T)
    (hD : Acts B ξ ρ A D) (σ : Γ) (x : H) (p : Space B ξ) :
    D σ (T.left x p) = T.left (ρ σ x) (D σ p) ∧ D σ (T.right p x) = T.right (D σ p) (ρ σ x) := by
  revert p
  refine Quot.ind ?_
  rintro ⟨g, e⟩
  change D σ (T.left x (pair B ξ g e)) = T.left (ρ σ x) (D σ (pair B ξ g e)) ∧
    D σ (T.right (pair B ξ g e) x) = T.right (D σ (pair B ξ g e)) (ρ σ x)
  rw [(hT x g e).1, (hT x g e).2, hD, hD, hD, (hT _ _ _).1, (hT _ _ _).2, map_mul, map_mul]
  exact ⟨rfl, rfl⟩

theorem fixed (hD : Acts B ξ ρ A D) (g : H) (e : E) :
    (∀ σ, D σ (pair B ξ g e) = pair B ξ g e) ↔
      ∀ σ, ρ σ g * (ξ ((B.chart e).symm (A σ e))).val = g := by
  apply forall_congr'
  intro σ
  rw [hD, ← (chart B ξ e).symm.injective.eq_iff]
  change coordinate B ξ e (pair B ξ (ρ σ g) (A σ e)) = coordinate B ξ e (pair B ξ g e) ↔ _
  rw [coordinate_self, coordinate_pair]

end CentralProduct
open CentralProduct

theorem centralProduct : CentralProductStatement.{u} := by
  intro Z E H Γ _ _ _ B ξ
  obtain ⟨e⟩ := B.nonempty
  have hT := multiplies B ξ e
  refine ⟨pair_eq B ξ, fun f => (chart B ξ f).bijective, spaceAt B ξ e, hT, inner hT, ?_⟩
  intro ρ A h
  have hD : Acts B ξ ρ A (action h) := fun _ _ _ => rfl
  exact ⟨action h, hD, respects hT hD, fixed hD⟩

end Langlands.Endoscopy.MW
