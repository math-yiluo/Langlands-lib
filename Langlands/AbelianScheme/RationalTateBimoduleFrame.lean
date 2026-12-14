import Langlands.AbelianVariety.FiniteField.RationalTateInjective
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.Algebra.CentralSimpleRegularComparison

/-! # The regular bimodule on a geometric Tate module -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianScheme
open Tate.PrimeAdic CentralSimple

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

universe u
variable {k : Type u} [Field k] (B : AbelianScheme (Spec (.of k)))
  (ℓ : ℕ) [Fact ℓ.Prime]
local notation "pt" => Over.mk (𝟙 (Spec (.of k)))
local notation "L" => ℚ_[ℓ]
local notation "V" => Rational B (pt) ℓ
local notation "act" => rationalEndAction (pt) ℓ B

variable {K F D : Type*} [Field K] [Field F] [Ring D] [Algebra K F] [Algebra K D]
  [Algebra ℚ F] [Algebra ℚ D] (i : F →ₐ[K] D) (u : D →+* End0 B) (v : F →+* End0 B)

/-- A frame identifying a geometric Tate module with the base change
of a rational algebra, with field action by right multiplication. -/
structure RationalTateBimoduleFrame where
  frame : (L ⊗[ℚ] D) ≃ₗ[L] V
  left : ∀ a x, act (u a) (frame x) = frame ((1 ⊗ₜ[ℚ] a) * x)
  right : ∀ b x, act (v b) (frame x) = frame (x * (1 ⊗ₜ[ℚ] i b))

namespace RationalTateBimoduleFrame

variable [IsAlgClosed k]

private theorem faithful (hℓ : (ℓ : k) ≠ 0) :
    Function.Injective (AlgHom.liftEquiv ℚ L (End0 B) (Module.End L V) (act)) := by
  let e := CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of B)
  let t := e.toLinearMap.baseChange L
  have ht : Function.Injective t :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) e.toLinearMap e.injective
  have he (w) : extendRationalTateHomMapAt B B ℓ (pt) (t w) =
      AlgHom.liftEquiv ℚ L (End0 B) (Module.End L V) (act) w := by
    induction w using TensorProduct.inductionOn with
    | tmul c y => rfl
    | add z w hz hw => rw [_root_.map_add, _root_.map_add, _root_.map_add, hz, hw]
  intro x y h
  apply ht
  apply extendRationalTateHomMapAt_injective_at_identity B B ℓ hℓ
  rw [he, he, h]

theorem rank {g : ℕ} (hB : B.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0) :
    Module.Finite L V ∧ Module.finrank L V = 2 * g := by
  have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  exact (geometricPrimeAdicRank _ B g hB ℓ hu k (𝟙 _)).2

variable [FiniteDimensional K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ D]

/-- A faithful joint action of the expected degree gives a frame when
the scalar-extended centralizer of the field in the algebra is commutative. -/
theorem nonempty (hc : ∀ b a, Commute (v b) (u a))
    (he : ∀ c : K, v (algebraMap K F c) = u (algebraMap K D c))
    (hcent : ∀ x y : L ⊗[ℚ] D, (∀ b, Commute x (1 ⊗ₜ[ℚ] i b)) →
      (∀ b, Commute y (1 ⊗ₜ[ℚ] i b)) → Commute x y)
    {g : ℕ} (hB : B.HasRelativeDimension g) (hd : Module.finrank ℚ D = 2 * g)
    (hℓ : (ℓ : k) ≠ 0) : Nonempty (RationalTateBimoduleFrame B ℓ i u v) := by
  obtain ⟨hfin, hv⟩ := rank B ℓ hB hℓ
  let _ := hfin
  have hd' := hd.trans hv.symm
  let : Nontrivial V := Module.finrank_pos_iff.mp (by rw [← hd']; exact Module.finrank_pos)
  let : Nontrivial (End0 B) := (act).toRingHom.domain_nontrivial
  let j := jointAction v u hc he
  let t := Algebra.TensorProduct.map (AlgHom.id L L) j
  have ht : Function.Injective t := Module.Flat.lTensor_preserves_injective_linearMap
    (M := L) j.toLinearMap (jointAction_injective v u hc he)
  let τ := (AlgHom.liftEquiv ℚ L (End0 B) (Module.End L V) (act)).comp t
  obtain ⟨e, he'⟩ := exists_regular_frame i L hcent τ ((faithful B ℓ hℓ).comp ht) hd'
  have he'' (b a x) : e ((1 ⊗ₜ[ℚ] a) * x * (1 ⊗ₜ[ℚ] i b)) = act (v b * u a) (e x) := by
    have h := he' b a x
    change _ = ((1 : L) • act (v b * u a)) (e x) at h
    rwa [one_smul] at h
  refine ⟨e, ?_, ?_⟩
  · intro a x
    have h := he'' 1 a x
    rw [map_one, ← Algebra.TensorProduct.one_def, mul_one, map_one, one_mul] at h
    exact h.symm
  · intro b x
    have h := he'' b 1 x
    rw [← Algebra.TensorProduct.one_def, one_mul, map_one, mul_one] at h
    exact h.symm

/-- A field action of full degree alone gives the regular field frame. -/
theorem field (ρ : F →+* End0 B) {g : ℕ} (hB : B.HasRelativeDimension g)
    (hd : Module.finrank ℚ F = 2 * g) (hℓ : (ℓ : k) ≠ 0) :
    Nonempty (RationalTateBimoduleFrame B ℓ (AlgHom.id F F) ρ ρ) := by
  exact nonempty B ℓ _ ρ ρ (fun b a => (Commute.all b a).map ρ) (fun _ => rfl)
    (fun x y _ _ => Commute.all x y) hB hd hℓ

end RationalTateBimoduleFrame
end Langlands.AbelianScheme
