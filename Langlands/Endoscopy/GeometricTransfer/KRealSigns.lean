import Langlands.Endoscopy.GeometricTransfer.KRowShifts

/-! # Signs on the real group of rational classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer
open TwistedConjugacy StableOrbit LocalDuality SimultaneousTransfer

namespace KFrame

theorem quadratic_h1 {G A : Type*} [Group G] [Fintype G] [TopologicalSpace G]
    [CommGroup A] [MulDistribMulAction G A] (h : Fintype.card G = 2)
    (x : LocallyConstantH1 G A) : x * x = 1 := by
  obtain ⟨z, hz, he⟩ := x.property
  rw [show x = lcClass z hz from Subtype.ext he.symm]
  let u : A := ∏ τ, z.val τ
  refine Subtype.ext (Quotient.sound ⟨u, fun σ => ?_⟩)
  change 1 = u⁻¹ * (z.val σ * z.val σ) * σ • u
  have e := TorusH1.prod_cocycle (MulDistribMulAction.toMulAut G A) z.val z.property σ
  rw [h, pow_two] at e
  change z.val σ * z.val σ * σ • u = u at e
  rw [mul_assoc u⁻¹, e, inv_mul_cancel]

local notation "L" => AlgebraicClosure ℝ
local notation "Γ" => (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ)

theorem real_card : Nat.card Γ = 2 := by
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let f := IsAlgClosure.equiv ℝ L ℂ
  let : FiniteDimensional ℝ L := FiniteDimensional.of_injective f.toLinearMap f.injective
  rw [IsGalois.card_aut_eq_finrank, f.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

theorem real_h1 {A : Type*} [CommGroup A] [MulDistribMulAction Γ A]
    (x : LocallyConstantH1 Γ A) : x * x = 1 := by
  let : Finite Γ := Nat.finite_of_card_ne_zero (by rw [real_card]; decide)
  let := Fintype.ofFinite Γ
  exact quadratic_h1 (by rw [← Nat.card_eq_fintype_card, real_card]) x

variable {K : MW.KSpace} {p : K.points} {m : RegularModel (K.θ p.1) p.2}
  {hθ : FiniteGeometricOuterOrder (K.θ p.1)}

theorem class_mul_self (x : classSubgroup m hθ) : x * x = 1 :=
  Subtype.ext (real_h1 x.val)

theorem character_inv (χ : classSubgroup m hθ →* ℂˣ) (x : classSubgroup m hθ) :
    (χ x)⁻¹ = χ x := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, class_mul_self, map_one]

theorem character_sign (χ : classSubgroup m hθ →* ℂˣ) (x : classSubgroup m hθ) :
    χ x = 1 ∨ χ x = -1 := by
  have h : (χ x : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Units.val_mul, ← map_mul, class_mul_self, map_one, Units.val_one]
  exact (sq_eq_one_iff.mp h).imp (fun e => Units.ext e) (fun e => Units.ext e)

end KFrame

namespace KDiagram.OrbitRows
open KFrame KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ)

/-- Each nonidentity rational class can be detected by an available minus sign. -/
def SignSeparation : Prop := ∀ x : classSubgroup m hθ, x ≠ 1 →
  ∃ χ : classSubgroup m hθ →* ℂˣ, B.Allows χ ∧ χ x = -1

private theorem sign_iff {A : Type*} [CommGroup A] (P : (A →* ℂˣ) → Prop)
    (h : ∀ (χ : A →* ℂˣ) (x : A), χ x = 1 ∨ χ x = -1) :
    (∀ x : A, x ≠ 1 → ∃ χ, P χ ∧ χ x = -1) ↔
      (∀ x : A, x ≠ 1 → ∃ χ, P χ ∧ χ x ≠ 1) := by
  have hn : (-1 : ℂˣ) ≠ 1 := by
    intro e
    have : (-1 : ℂ) = 1 := congrArg Units.val e
    norm_num at this
  exact forall_congr' fun x => imp_congr_right fun _ => exists_congr fun χ =>
    and_congr_right fun _ => ⟨fun e => e ▸ hn, (h χ x).resolve_left⟩

theorem signSeparation_iff : B.SignSeparation ↔ B.Separates :=
  sign_iff B.Allows (character_sign (m := m) (hθ := hθ))

end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
