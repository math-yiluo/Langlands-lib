import Langlands.Endoscopy.Classical.ReflectionFields
import Mathlib.FieldTheory.Galois.Infinite

/-! # Fields fixed by the classical root stabilizers -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Splitting
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open CoTempered.MainDiagram
open scoped Classical

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)} {f : Family} {k r : ℕ}
  (D : Splitting f ψ)

local notation "Γ" => (AlgebraicClosure F.Carrier ≃ₐ[F.Carrier] AlgebraicClosure F.Carrier)

private theorem diagram_index (hf : f = .outerD ∨ f.unitary = true) :
    D.field.K.field.fixingSubgroup.index = 2 := by
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : IsGalois F.Carrier (AlgebraicClosure F.Carrier) := ⟨⟩
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact D.degree hf

/-- Absolute Galois action on cocharacters in the chosen coordinates. -/
def torusAction : Γ →* Equiv.Perm (Torus k r) where
  toFun σ := if σ ∈ D.field.K.field.fixingSubgroup then 1 else
    ⟨starAction f, starAction f, star_twice f, star_twice f⟩
  map_one' := by rw [ite_eq_left (Subgroup.one_mem _)]
  map_mul' σ τ := by
    have he (t : Torus k r) :
        (⟨starAction f, starAction f, star_twice f, star_twice f⟩ : Equiv.Perm (Torus k r)) t =
          starAction f t := rfl
    ext t : 1
    by_cases hf : f = .outerD ∨ f.unitary = true
    · rw [Subgroup.mul_mem_iff_of_index_two (D.diagram_index hf)]
      by_cases hσ : σ ∈ D.field.K.field.fixingSubgroup <;>
        by_cases hτ : τ ∈ D.field.K.field.fixingSubgroup <;>
        simp [hσ, hτ, Equiv.Perm.mul_apply, he, (star_twice f) t]
    · have hi : ∀ t : Torus k r, starAction f t = t := by
        intro t
        simp [starAction, (not_or.mp hf).1, (not_or.mp hf).2]
      simp only [Equiv.Perm.mul_apply]
      split_ifs <;> simp [he, hi]

theorem torusAction_apply (σ : Γ) (t : Torus k r) :
    D.torusAction σ t = if σ ∈ D.field.K.field.fixingSubgroup then t else starAction f t := by
  unfold torusAction
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split <;> rfl

/-- Stabilizer of a character under pullback on the absolute torus. -/
def characterStabilizer (c : Torus k r → ℤ) : Subgroup Γ where
  carrier := {σ | ∀ t, c (D.torusAction σ t) = c t}
  one_mem' := by intro t; simp
  mul_mem' {σ τ} hσ hτ t := by
    rw [map_mul, Equiv.Perm.mul_apply, hσ, hτ]
  inv_mem' {σ} hσ t := by
    simpa using (hσ (D.torusAction σ⁻¹ t)).symm

theorem simpleStabilizer (a : Transverse f k r) :
    D.characterStabilizer (fun t => lift t a) =
      if diagram a = .fixed then ⊤ else D.field.K.field.fixingSubgroup := by
  ext σ
  change (∀ t, lift (D.torusAction σ t) a = lift t a) ↔ _
  have e := stabilizer (fun τ : Γ => decide (τ ∉ D.field.K.field.fixingSubgroup)) σ a
  simp only [torusAction_apply, decide_eq_true_eq, decide_eq_false_iff_not, not_not, ite_not] at e ⊢
  rw [e]
  split <;> simp_all

theorem sumStabilizer (a : Transverse f k r) :
    D.characterStabilizer (fun t => lift t a + lift (starAction f t) a) = ⊤ := by
  apply top_unique
  intro σ _ t
  rw [torusAction_apply]
  split
  · rfl
  · dsimp only
    rw [(star_twice f) t, add_comm]

variable (μ : SelfDualMeasure F (baseExtension F) ψ)

/-- The field attached to each isolated absolute simple root in the rank-one subsystem. -/
theorem sl_fixedField (a : Transverse f k r) {K : RootField ψ} (hK : K ∈ D.sl μ (diagram a)) :
    IntermediateField.fixedField (D.characterStabilizer (fun t => lift t a)) = K.K.field := by
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : IsGalois F.Carrier (AlgebraicClosure F.Carrier) := ⟨⟩
  rw [simpleStabilizer]
  cases ha : diagram a <;> simp [sl,ha] at hK
  · subst K
    rw [ite_eq_left rfl, ← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
    rfl
  · subst K
    rw [ite_eq_right (by decide), InfiniteGalois.fixedField_fixingSubgroup]

/-- For a linked pair the sum defines the base field and a single simple root
defines the quadratic field. -/
theorem su_fixedFields (a : Transverse f k r) {B K : RootField ψ}
    (h : (B,K) ∈ D.su μ (diagram a)) :
    IntermediateField.fixedField
      (D.characterStabilizer (fun t => lift t a + lift (starAction f t) a)) = B.K.field ∧
    IntermediateField.fixedField (D.characterStabilizer (fun t => lift t a)) = K.K.field := by
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : IsGalois F.Carrier (AlgebraicClosure F.Carrier) := ⟨⟩
  cases ha : diagram a <;> simp [su,ha] at h
  obtain ⟨rfl,rfl⟩ := h
  rw [sumStabilizer, ← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup,
    simpleStabilizer, ha, ite_eq_right (by decide), InfiniteGalois.fixedField_fixingSubgroup]
  exact ⟨rfl,rfl⟩

end Langlands.Endoscopy.ClassicalReflection.Splitting
