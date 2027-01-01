import Langlands.Stabilization.Descent.DescentInertia

/-! # The fixed point calculation at unramified places -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter GeometricCoefficients Global

namespace InertiaLift

variable {W : Type} [Group W] {L : TwistedMatrixLGroup W}
  {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
  {P : InertiaCover L A C} {T : Subgroup (ComplexGL L.n)} {s t r : ComplexGL L.n}
  (I : InertiaLift P T s t r)

private theorem adjusted :
    let a := I.s' * (I.x * (P.τ I.x)⁻¹)
    let b := I.t' * (I.σ I.x * I.x⁻¹)
    b * (P.τ b)⁻¹ = I.σ a * a⁻¹ := by
  dsimp only
  rw [map_mul, map_mul P.τ, map_inv, I.commute, map_mul I.σ, map_mul I.σ, map_inv]
  conv_rhs =>
    rw [show I.σ I.s' = I.t' * (P.τ I.t')⁻¹ * I.s' from
      (eq_mul_inv_iff_mul_eq.mp I.relation).symm]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private theorem fixed_lift {a b : A} (h : b * (P.τ b)⁻¹ = I.σ a * a⁻¹) :
    P.j a * P.θ ((P.j b)⁻¹ * I.n) = (P.j b)⁻¹ * I.n * P.j a := by
  have he : a * (P.τ b)⁻¹ = b⁻¹ * I.σ a := by
    rw [← (eq_mul_inv_iff_mul_eq.mp h)]
    rw [← mul_assoc, inv_mul_cancel_left, mul_comm]
  have hj := congrArg P.j he
  rw [map_mul, map_inv, map_mul, map_inv, I.action] at hj
  rw [map_mul, map_inv, P.torus, I.fixed, ← mul_assoc, hj]
  group

private theorem image_mem {a : A} {y : C} (hy : P.j a * P.θ y = y * P.j a)
    (hs : ∃ z ∈ center L.toMatrixLGroup, s = z * P.π (P.j a)) :
    P.π y ∈ connectedComponentIn {g | g ∈ L.dual ∧ s * L.twist * g = g * (s * L.twist)} 1 := by
  have hp := (P.connected a).image P.π P.π.continuous.continuousOn
  refine hp.subset_connectedComponentIn ⟨1, by simp, map_one _⟩ ?_ ⟨y, hy, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨z,hz,rfl⟩ := hs
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ (P.dual g)
  have he := congrArg P.π (show P.j a * P.θ g = g * P.j a from hg)
  rw [map_mul, map_mul, P.equivariant] at he
  refine ⟨P.dual g, ?_⟩
  calc
    _ = z * (P.π (P.j a) * (L.twist * P.π g * L.twist⁻¹)) * L.twist := by group
    _ = _ := by rw [he, ← mul_assoc z, ← hc]; group

private theorem section_mem (hT : T ≤ L.dual) (hs : ∀ y ∈ T, s * y = y * s)
    [TopologicalSpace W] {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (hD : D.s = s * L.twist) (I : InertiaLift P T s t r) : t⁻¹ * r ∈ D.dual := by
  have hdual : (D.dual : Set (ComplexGL L.n)) =
      connectedComponentIn {g | g ∈ L.dual ∧ s * L.twist * g = g * (s * L.twist)} 1 := by
    rw [← hD]
    exact D.dual_eq
  let b := I.t' * (I.σ I.x * I.x⁻¹)
  have h₁ : t⁻¹ * P.π (P.j b) ∈ (D.dual : Set (ComplexGL L.n)) := by
    rw [hdual]
    refine connectedComponentIn_mono 1 ?_ I.first
    rintro g ⟨hg,he⟩
    exact ⟨hT hg, by rw [mul_assoc, he, ← mul_assoc, hs g hg, mul_assoc]⟩
  have h₂ : P.π ((P.j b)⁻¹ * I.n) ∈ (D.dual : Set (ComplexGL L.n)) := by
    rw [hdual]
    exact image_mem (I.fixed_lift I.adjusted) I.second
  have he := D.dual.mul_mem h₁ h₂
  rw [map_mul P.π, map_inv P.π, I.image, ← mul_assoc, mul_inv_cancel_right] at he
  exact he

end InertiaLift

theorem descentInertia : DescentInertiaStatement := by
  intro F _ _ X V G T s t r hT hs hG hsec A C _ _ _ P lifts v hv w hw
  let u := X.base.localization (.inr v) w
  obtain ⟨I⟩ := lifts v hv w hw
  have hu : ((t u)⁻¹ * r u, (1 : X.base.W)) ∈ G.datum.group :=
    InertiaLift.section_mem hT hs G.datum hG I
  change (1, u) ∈ G.datum.group
  simpa only [Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_one, one_mul, inv_mul_cancel]
    using G.datum.group.mul_mem (G.datum.group.inv_mem hu) (hsec u)

end Langlands.Stabilization.Descent
