import Langlands.Shimura.Unitary.CentralExchangeCayley
import Langlands.TraceFormula.TwistedOrbital

/-! # Twisted centralizers through a central exchange splitting -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.TraceFormula

section TwistedCentralizerAlgebra

variable {R C : Type*} [CommRing R] [Ring C] [Algebra R C]

/-- The twisted centralizer subalgebra `{v | u Φ(v) = v u}` of an algebra automorphism `Φ`. -/
def twistedCentralizerSubalgebra (Φ : C ≃ₐ[R] C) (u : C) : Subalgebra R C where
  carrier := {v | u * Φ v = v * u}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, mul_add, ha, hb, add_mul]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, AlgEquiv.commutes]
    exact (Algebra.commutes r u).symm

theorem mem_twistedCentralizerSubalgebra (Φ : C ≃ₐ[R] C) (u v : C) :
    v ∈ twistedCentralizerSubalgebra Φ u ↔ u * Φ v = v * u := Iff.rfl

/-- The units of the twisted centralizer subalgebra of a unit `u` are the twisted centralizer of
`u` in the unit group, for the automorphism of the units induced by `Φ`. -/
def twistedCentralizerUnitsEquiv (Φ : C ≃ₐ[R] C) (u : Cˣ) :
    twistedCentralizer (Units.map Φ.toAlgHom.toRingHom.toMonoidHom) u ≃*
      (twistedCentralizerSubalgebra Φ (u : C))ˣ where
  toFun g :=
    have hg : (u : C) * Φ g.1 = g.1 * u := by
      have h := (mem_twistedCentralizer _ _ _).1 g.2
      have h' := congrArg Units.val (congrArg (g.1 * ·) h)
      simp only [Units.val_mul, ← mul_assoc] at h'
      simpa [Units.coe_map] using h'
    have hg' : (u : C) * Φ ↑(g.1⁻¹) = ↑(g.1⁻¹) * u := by
      have h1 : Φ ↑(g.1⁻¹) * Φ g.1 = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      calc (u : C) * Φ ↑(g.1⁻¹)
          = ↑(g.1⁻¹) * (g.1 * u) * Φ ↑(g.1⁻¹) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑(g.1⁻¹) * (u * Φ g.1) * Φ ↑(g.1⁻¹) := by rw [hg]
        _ = ↑(g.1⁻¹) * u * (Φ g.1 * Φ ↑(g.1⁻¹)) := by simp only [mul_assoc]
        _ = ↑(g.1⁻¹) * u := by rw [← map_mul, Units.mul_inv, map_one, mul_one]
    { val := ⟨g.1, hg⟩
      inv := ⟨↑(g.1⁻¹), hg'⟩
      val_inv := Subtype.ext (by simp)
      inv_val := Subtype.ext (by simp) }
  invFun v :=
    ⟨⟨(v.1 : C), (v⁻¹.1 : C), congrArg Subtype.val v.val_inv, congrArg Subtype.val v.inv_val⟩, by
      rw [mem_twistedCentralizer]
      apply Units.ext
      have hv : (u : C) * Φ v.1 = v.1 * u := v.1.2
      have hinv : (v⁻¹.1 : C) * v.1 = 1 := congrArg Subtype.val v.inv_val
      simp only [Units.val_mul, Units.coe_map]
      change (v⁻¹.1 : C) * u * Φ v.1 = u
      rw [mul_assoc, hv, ← mul_assoc, hinv, one_mul]⟩
  left_inv g := by ext; rfl
  right_inv v := by ext; rfl
  map_mul' g g' := by ext; rfl

theorem twistedCentralizerUnitsEquiv_val (Φ : C ≃ₐ[R] C) (u : Cˣ)
    (g : twistedCentralizer (Units.map Φ.toAlgHom.toRingHom.toMonoidHom) u) :
    ((twistedCentralizerUnitsEquiv Φ u g : (twistedCentralizerSubalgebra Φ (u : C))ˣ) : C) =
      g.1 := rfl

end TwistedCentralizerAlgebra

/-- A group isomorphism intertwining two endomorphisms carries twisted centralizers onto
twisted centralizers. -/
def twistedCentralizerMulEquiv {G H : Type*} [Group G] [Group H] (Ψ : G ≃* H)
    (θG : G →* G) (θH : H →* H) (hθ : ∀ g, Ψ (θG g) = θH (Ψ g)) (δ : G) :
    twistedCentralizer θG δ ≃* twistedCentralizer θH (Ψ δ) where
  toFun g := ⟨Ψ g.1, by
    rw [mem_twistedCentralizer, ← hθ, ← map_inv, ← map_mul, ← map_mul,
      (mem_twistedCentralizer _ _ _).1 g.2]⟩
  invFun g := ⟨Ψ.symm g.1, by
    rw [mem_twistedCentralizer]
    apply Ψ.injective
    rw [map_mul, map_mul, map_inv, hθ, MulEquiv.apply_symm_apply]
    exact (mem_twistedCentralizer _ _ _).1 g.2⟩
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' g g' := by ext; simp

namespace AlgebraInvolution.CentralExchangeSplitting

variable {S : Type*} {B : Type*} [Field S] [Ring B] [Algebra S B]
variable {Q : Type*} [Ring Q] [Algebra S Q]
variable {τ : AlgebraInvolution S B} (P : CentralExchangeSplitting τ Q)

local notation "π" => P.projection

/-- **Twisted centralizers are read off in `Q`.** Let `ψB` and `ψQ` be ring automorphisms with
`π ∘ ψB = ψQ ∘ π` and `τ ∘ ψB = ψB ∘ τ`. For a similitude `x` and a tangent vector `(Z, t)` with
`ψQ t = t`, the twisted commutation `x ψB(Z) = Z x` holds exactly when
`π x ψQ(π Z) = π Z π x`. -/
theorem twistedCommute_iff_projection (hπ : ∀ s : S, π (algebraMap S B s) = algebraMap S Q s)
    (ψB : B ≃+* B) (ψQ : Q ≃+* Q) (hψ : ∀ b, π (ψB b) = ψQ (π b))
    (hτψ : ∀ b, τ (ψB b) = ψB (τ b)) (x : τ.similitudes) {z : B × S}
    (hz : z.1 + τ z.1 = algebraMap S B z.2) (ht : ψQ (algebraMap S Q z.2) = algebraMap S Q z.2) :
    (x.1.1 : B) * ψB z.1 = z.1 * x.1.1 ↔
      π (x.1.1 : B) * ψQ (π z.1) = π z.1 * π x.1.1 := by
  constructor
  · intro h
    rw [← hψ, ← _root_.map_mul, h, _root_.map_mul]
  · intro h
    refine P.eq_of_projection_eq (by rw [_root_.map_mul, _root_.map_mul, hψ, h]) ?_
    set X : Q := π (x.1.1 : B)
    set Xτ : Q := π (τ (x.1.1 : B))
    have hX : X * Xτ = algebraMap S Q (x.1.2 : S) := P.projection_mul_projection_involution hπ x
    have hXu : IsUnit X := (Units.map P.projection.toMonoidHom x.1.1).isUnit
    have hXτ : Xτ = (x.1.2 : S) • Ring.inverse X := by
      have := congrArg (Ring.inverse X * ·) hX
      simp only [← mul_assoc, Ring.inverse_mul_cancel _ hXu, one_mul] at this
      rw [this, Algebra.smul_def, Algebra.commutes]
    -- `ψQ (π Z) Xτ = Xτ π Z`
    have hcomm : ψQ (π z.1) * Xτ = Xτ * π z.1 := by
      have hinv : ψQ (π z.1) * Ring.inverse X = Ring.inverse X * π z.1 := by
        have h' := congrArg (fun y => Ring.inverse X * y * Ring.inverse X) h
        simp only [mul_assoc, Ring.mul_inverse_cancel _ hXu, mul_one] at h'
        simp only [← mul_assoc, Ring.inverse_mul_cancel _ hXu, one_mul] at h'
        exact h'
      rw [hXτ, mul_smul_comm, hinv, smul_mul_assoc]
    rw [τ.map_mul, τ.map_mul, _root_.map_mul, _root_.map_mul, hτψ, hψ,
      P.projection_involution_of_tangent hπ hz]
    change ψQ (algebraMap S Q z.2 - π z.1) * Xτ = Xτ * (algebraMap S Q z.2 - π z.1)
    rw [map_sub, ht, sub_mul, mul_sub, hcomm, Algebra.commutes]

end AlgebraInvolution.CentralExchangeSplitting

end Langlands.Shimura
