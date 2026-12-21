import Langlands.Endoscopy.Data.SL2TopologicalDual
import Langlands.Endoscopy.EllipticSL2.SchemeStatement
import Langlands.Endoscopy.EllipticSL2.RootCover

/-! # The symmetric coroot orbit in elliptic endoscopy for SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open GroupScheme EllipticSL2 Data.SL2EllipticTorus Parameter LocalDuality
open scoped Classical _root_.CategoryTheory.MonObj

/-- The pinned reflection word in the adjoint coordinates `(e,h,2f)`. -/
def reflection (c : ℂˣ) : ComplexGL 3 :=
  upper c * lower (-(2 * (c : ℂ))⁻¹) * upper c

/-- The coroot expressed using root groups, with arbitrary pinning scale `a`. -/
def corootWord (a c : ℂˣ) : ComplexGL 3 := reflection (a * c) * (reflection a)⁻¹

/-- Pull back the symmetric orbit cover to the rational points of the norm kernel
using the integer coordinate of the dual coroot. -/
def orbitPullback {F : Type} [Field F] (d : F) (m : ℤ) :
    Subgroup (rationalPoints (schemeTorus d).toGrp × ((Extension d)ˣ ⧸ scalarNorms d)) where
  carrier := {p | orbitProjection d p.2 = (rationalTorusEquiv d p.1) ^ m}
  one_mem' := by change orbitProjection d 1 = rationalTorusEquiv d 1 ^ m; simp
  mul_mem' := by
    intro p r hp hr
    change orbitProjection d (p.2 * r.2) = rationalTorusEquiv d (p.1 * r.1) ^ m
    rw [map_mul, hp, hr, map_mul, mul_zpow]
  inv_mem' := by
    intro p hp
    change orbitProjection d p.2⁻¹ = rationalTorusEquiv d p.1⁻¹ ^ m
    rw [map_inv, hp, map_inv, inv_zpow]

/-- Computation of (3.1.3) and the orbit construction of Remark 3.1.5 in the
adjoint matrix datum of the norm-one torus. All covers here are groups of points. -/
def OrbitStatement : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsSepClosed K] (d : F) [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)
    (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q),
    let h₂ : Module.finrank F (Extension d) = 2 := by apply QuadraticAlgebra.finrank_eq_two
    let D := quadraticDatum τ q hq h₂
    let WE := weilStabilizer τ q
    let n := weylHom WE ((weilStabilizer_index τ q hq).trans h₂)
    let emb := dualEmbedding F (Extension d) K h₂ τ
    let e := dualCoordinate F (Extension d) K h₂ τ
    let s := quadraticKappa F (Extension d) K h₂ τ
    IsMaximalTorus (T := schemeTorus d) (schemeEmbed d) ∧
    emb.range = D.dual ∧ emb s.val = D.s ∧
    (∃ b : ℂˣ, ∀ w : W, n w = if w ∈ WE then 1 else reflection b) ∧
    (∀ w v : W, n w * n v * (n (w * v))⁻¹ = 1) ∧
    (∀ (a : ℂˣ) (m : ℤ), (∀ c : ℂˣ, corootWord a c = emb (e.symm (c ^ m))) ↔ m = 2) ∧
    (∀ (g : ComplexGL 3) (w : W), (g, w) ∈ D.group → ∀ a c : ℂˣ,
      g * corootWord a c * g⁻¹ =
        if (q w).toAlgHom.comp τ = τ then corootWord a c else (corootWord a c)⁻¹) ∧
    (∀ (a : ℂˣ) (m : ℤ), (∀ c : ℂˣ, corootWord a c = emb (e.symm (c ^ m))) →
      ∃ f : orbitPullback d m ≃* rootCover d,
        ∀ p, (f p).val = (rationalTorusEquiv d p.val.1, p.val.2))

end Langlands.Endoscopy.Cover.EndoscopicSL2
