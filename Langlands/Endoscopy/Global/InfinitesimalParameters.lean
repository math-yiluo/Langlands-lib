import Langlands.Endoscopy.Global.Auxiliary
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The auxiliary shift on ordinary infinitesimal parameters -/

noncomputable section

open Langlands.Global Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped ComplexConjugate CategoryTheory.MonObj

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {R : Realization d}

namespace Realization.Auxiliary

abbrev Cartan (n : ℕ) := Fin n → ℂ
abbrev DualTorus (n : ℕ) := Fin n → ℂˣ

def expUnit (x : ℂ) : ℂˣ := Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)

def expTorus {n : ℕ} (x : Cartan n) : DualTorus n := fun i => expUnit (x i)

/-- Coordinates for the ordinary case of MW I.2.8, for one complex embedding at an
infinite place. The two torus maps have self-centralizing image in the respective dual
groups. The equation for `b` uses the matrix components of the actual L-embedding. -/
structure ArchChart (A : R.Auxiliary) (v : NumberField.InfinitePlace F) where
  n : ℕ
  m : ℕ
  k : ℕ
  torus : DualTorus n →* ComplexGL S.L.n
  upstairs : DualTorus m →* ComplexGL A.galoisL.n
  torus_inj : Function.Injective torus
  upstairs_inj : Function.Injective upstairs
  torus_continuous : Continuous torus
  upstairs_continuous : Continuous upstairs
  mem : ∀ t, torus t ∈ S.dual
  mem_aux : ∀ t, upstairs t ∈ A.galoisL.dual
  maximal : ∀ x ∈ S.dual, (∀ t, Commute x (torus t)) → ∃ t, torus t = x
  maximal_aux : ∀ x ∈ A.galoisL.dual, (∀ t, Commute x (upstairs t)) → ∃ t, upstairs t = x
  over_one : ∀ t, (torus t, (1 : S.W)) ∈ d.datum.group
  dualMap : DualTorus n →* DualTorus m
  embedded : ∀ t, (A.embedding ⟨(torus t, 1), over_one t⟩).1 = upstairs (dualMap t)
  inc : Cartan n →ₗ[ℂ] Cartan m
  differential : ∀ x, dualMap (expTorus x) = expTorus (inc x)
  injective : Function.Injective inc
  restrict : Cartan m →ₗ[ℂ] Cartan k
  exactness : LinearMap.range inc = LinearMap.ker restrict
  surjective : Function.Surjective restrict
  wc : ℂˣ →ₜ* S.Wv (.inl v)
  wc_inj : Function.Injective wc
  over_complex : ∀ z, S.localProjection (.inl v) (wc z) = 1
  lift : ℂˣ → d.datum.group
  lift_over : ∀ z, (lift z).val.2 = S.localization (.inl v) (wc z)
  trivial_action : ∀ z, ∀ y ∈ d.datum.dual, Commute (lift z).val.1 y
  g : ℂˣ → DualTorus n
  zeta : ℂˣ → DualTorus m
  source_coord : ∀ z, torus (g z) = (lift z).val.1
  aux_coord : ∀ z, upstairs (zeta z) = (A.embedding (lift z)).1
  b : Cartan m
  bBar : Cartan m
  exponent : ∀ w : ℂ, expTorus (w • b + (conj w) • bBar) =
    (zeta (expUnit w))⁻¹ * dualMap (g (expUnit w))
  kernelNorm : Fin k → ℂˣ →* A.extension.globalKernel.LocalPoints (.inl v)
  mu : Cartan k
  muBar : Cartan k
  character : ∀ i w, A.kernelCharacter.localCharacter (.inl v) (kernelNorm i (expUnit w)) =
    expUnit (w * mu i + conj w * muBar i)
  sign : restrict b = -mu

namespace ArchChart

variable {A : R.Auxiliary} {v : NumberField.InfinitePlace F} (C : A.ArchChart v)

/-- Upstairs parameters with the prescribed kernel infinitesimal character. -/
abbrev Fibre := {ν : Cartan C.m // C.restrict ν = C.mu}

/-- The quotient of the two Cartans by the antidiagonal, written in the ordinary
complement. The class of `(-ν,λ)` has coordinate `-ν + inc λ`. -/
def quotientCoord (p : Cartan C.m × Cartan C.n) : Cartan C.m := p.1 + C.inc p.2

theorem antidiagonal (x : Cartan C.n) : C.quotientCoord (C.inc x, -x) = 0 := by
  simp [quotientCoord]

theorem inc_restrict (x : Cartan C.n) : C.restrict (C.inc x) = 0 := by
  rw [← LinearMap.mem_ker, ← C.exactness]
  exact ⟨x, rfl⟩

/-- The affine map from ordinary to auxiliary parameters. -/
def toAux (x : Cartan C.n) : C.Fibre :=
  ⟨C.inc x - C.b, by rw [map_sub, C.inc_restrict, C.sign, zero_sub, neg_neg]⟩

/-- The parameter of a transferred distribution, in source coordinates. -/
def toSource (y : C.Fibre) : Cartan C.n := C.inc.leftInverse (y.val + C.b)

theorem inc_toSource (y : C.Fibre) : C.inc (C.toSource y) = y.val + C.b := by
  have hm : y.val + C.b ∈ LinearMap.range C.inc := by
    rw [C.exactness, LinearMap.mem_ker, map_add, y.property, C.sign, add_neg_cancel]
  obtain ⟨x, hx⟩ := hm
  unfold toSource
  rw [← hx, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr C.injective)]

@[simp] theorem toSource_toAux (x : Cartan C.n) : C.toSource (C.toAux x) = x := by
  apply C.injective
  rw [C.inc_toSource]
  exact sub_add_cancel _ _

@[simp] theorem toAux_toSource (y : C.Fibre) : C.toAux (C.toSource y) = y := by
  apply Subtype.ext
  change C.inc (C.toSource y) - C.b = y.val
  rw [C.inc_toSource, add_sub_cancel_right]

def parameters : Cartan C.n ≃ C.Fibre :=
  ⟨C.toAux, C.toSource, C.toSource_toAux, C.toAux_toSource⟩

theorem comparison (x : Cartan C.n) (y : C.Fibre) :
    C.quotientCoord (-y.val, x) = C.b ↔ C.toSource y = x := by
  change -y.val + C.inc x = C.b ↔ _
  constructor
  · intro h
    apply C.injective
    rw [C.inc_toSource, ← h, add_neg_cancel_left]
  · rintro rfl
    rw [C.inc_toSource, neg_add_cancel_left]

/-- The shift in the auxiliary parameter of a given source infinitesimal character. -/
theorem auxiliary_shift (x : Cartan C.n) :
    C.quotientCoord (-(C.toAux x).val, x) = C.b := (C.comparison _ _).mpr (C.toSource_toAux x)

end ArchChart
end Realization.Auxiliary
end Langlands.Endoscopy.Global
