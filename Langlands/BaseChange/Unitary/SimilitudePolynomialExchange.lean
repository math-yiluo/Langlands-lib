import Langlands.BaseChange.Unitary.SimilitudePolynomialPoint
import Langlands.BaseChange.Unitary.SimilitudeSplitIntertwiner

/-! # Polynomial centralizers in the ambient algebra of a similitude group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField Polynomial
open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

namespace SimilitudeExchange

variable {R A D : Type} [CommRing R] [Ring A] [Algebra R A] [Ring D]
  {σ : AlgebraInvolution R A} (P : SimilitudeExchange σ)

/-- Exchange the two summands used for a correction. -/
def swap : SimilitudeExchange σ where
  e := 1 - P.e
  idem := by rw [sub_mul, one_mul, mul_sub, mul_one, P.idem, sub_self, sub_zero]
  central x := by rw [sub_mul, mul_sub, one_mul, mul_one, P.central]
  exchange := by rw [map_sub, apply_one, P.exchange]

include P in
theorem eq_one_of_corrections (u : Aˣ) (f : A →+* D)
    (h : ∀ Q : SimilitudeExchange σ, f ((Q.correction u).val.1 : A) = 1) : f u = 1 := by
  have aux (Q : SimilitudeExchange σ) : f Q.e * f u = f Q.e := by
    have he : Q.e * ((Q.correction u).val.1 : A) = Q.e * u := by
      change Q.e * Q.join u (σ (↑u⁻¹)) = _
      rw [join, mul_add, ← mul_assoc, Q.idem, ← mul_assoc, mul_sub, mul_one, Q.idem,
        sub_self, zero_mul, add_zero]
    rw [← _root_.map_mul, ← he, _root_.map_mul, h, mul_one]
  have he := aux P.swap
  change f (1 - P.e) * f u = f (1 - P.e) at he
  rwa [map_sub, _root_.map_one, sub_mul, one_mul, aux, sub_left_inj] at he

end SimilitudeExchange

variable {k F K B : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K]
  [Algebra k K] [IsScalarTower k F K] [Ring B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (σ : AlgebraInvolution k B)

local notation "P" => Polynomial K
local notation "G" => globalSimilitudeGroup b σ
local notation "χ" A:max => affinePointsEquiv b σ (CommAlgCat.of k A)
local notation "c" => (Algebra.ofId K (Polynomial K)).restrictScalars k
local notation "s" => (Algebra.ofId F (Polynomial K)).restrictScalars k
local notation "ev" a:max => (Polynomial.aeval (R := K) (a : K)).restrictScalars k

private theorem polynomial_unit_one (x : (G).affinePoints (CommAlgCat.of k F))
    (hx : SimilitudePolynomialRigidity K x) (E : SimilitudeExchange (σ.baseChange P))
    (u : (P ⊗[k] B)ˣ)
    (hu : Commute (u : P ⊗[k] B) (changeCoefficients s (((χ F) x).val.1 : F ⊗[k] B)))
    (h0 : changeCoefficients (ev 0) (u : P ⊗[k] B) = 1) :
    changeCoefficients (ev 1) (u : P ⊗[k] B) = 1 := by
  apply E.eq_one_of_corrections u (changeCoefficients (ev 1)).toRingHom
  intro Q
  let y := (χ P).symm (Q.correction u)
  have hc : Commute y ((G).affinePointMap (CommAlgCat.ofHom s) x) := by
    apply (χ P).injective
    have hn : (χ P) ((G).affinePointMap (CommAlgCat.ofHom s) x) = σ.pointsMap s ((χ F) x) :=
      affinePointsEquiv_naturality b σ (CommAlgCat.ofHom s) x
    rw [_root_.map_mul, _root_.map_mul, hn, show (χ P) y = Q.correction u from MulEquiv.apply_symm_apply _ _]
    exact Q.correction_intertwines u _ _ rfl (Units.ext hu.eq)
  have he := congrArg (χ K) (hx y hc (Polynomial.aeval (1 : K)) (Polynomial.aeval (0 : K)))
  have hn (a : K) : (χ K) ((G).affinePointMap (CommAlgCat.ofHom (ev a)) y) =
      σ.pointsMap (ev a) ((χ P) y) := affinePointsEquiv_naturality b σ (CommAlgCat.ofHom (ev a)) y
  rw [hn, hn, show (χ P) y = Q.correction u from MulEquiv.apply_symm_apply _ _] at he
  have hv := congrArg (fun z : (σ.baseChange K).similitudes => (z.val.1 : K ⊗[k] B)) he
  change changeCoefficients (ev 1) ((Q.correction u).val.1 : P ⊗[k] B) = 1
  refine hv.trans ?_
  have hi : changeCoefficients (ev 0) (↑u⁻¹ : P ⊗[k] B) = 1 := by
    have he' := congrArg (changeCoefficients (ev 0)) (Units.mul_inv u)
    rwa [_root_.map_mul, h0, one_mul, _root_.map_one] at he'
  change changeCoefficients (ev 0) (Q.join u (σ.baseChange P (↑u⁻¹))) = 1
  rw [SimilitudeExchange.join, map_add, _root_.map_mul, _root_.map_mul, changeCoefficients_involution,
    hi, apply_one, h0, mul_one, mul_one, map_sub, _root_.map_one, add_sub_cancel]

private theorem exists_linear_unit {A : Type} [Ring A] (r m z : A) (hr : ∀ a, Commute r a)
    (hm : m * m = 0) (hz : Commute m z) :
    ∃ u : Aˣ, (u : A) = 1 + r * m ∧ Commute (u : A) z := by
  have hsq : r * m * (r * m) = 0 := by
    rw [mul_assoc, ← mul_assoc m, ← (hr m).eq, mul_assoc, hm, mul_zero, mul_zero]
  refine ⟨⟨1 + r * m, 1 - r * m, ?_, ?_⟩, rfl, (Commute.one_left _).add_left ((hr _).mul_left hz)⟩
  · rw [mul_sub, mul_one, add_mul, one_mul, hsq, add_zero, add_sub_cancel_right]
  · rw [mul_add, mul_one, sub_mul, one_mul, hsq, sub_zero, sub_add_cancel]

/-- Polynomial rigidity on the group excludes commuting square-zero elements
even in the full geometric algebra, when the involution exchanges two summands. -/
theorem similitude_no_square_zero_of_exchange (x : (G).affinePoints (CommAlgCat.of k F))
    (hx : SimilitudePolynomialRigidity K x) (E : SimilitudeExchange (σ.baseChange P))
    (n : K ⊗[k] B) (hn : Commute (changeCoefficients ((Algebra.ofId F K).restrictScalars k)
      (((χ F) x).val.1 : F ⊗[k] B)) n) (hn2 : n * n = 0) : n = 0 := by
  let r := algebraMap P (P ⊗[k] B) X
  let m := changeCoefficients c n
  have hr (z : P ⊗[k] B) : Commute r z := Algebra.commutes _ _
  have hm : m * m = 0 := by unfold m; rw [← _root_.map_mul, hn2, map_zero]
  have hcomm : Commute m (changeCoefficients s (((χ F) x).val.1 : F ⊗[k] B)) := by
    have he := hn.symm.map (changeCoefficients c)
    have heq : (c).comp ((Algebra.ofId F K).restrictScalars k) = s := by
      apply AlgHom.ext
      intro a
      exact (IsScalarTower.algebraMap_apply F K (Polynomial K) a).symm
    rw [← AlgHom.comp_apply (changeCoefficients c), ← changeCoefficients_comp, heq] at he
    exact he
  obtain ⟨u, hval, hu⟩ := exists_linear_unit r m _ hr hm hcomm
  have eval_u (a : K) : changeCoefficients (ev a) (u : P ⊗[k] B) =
      1 + algebraMap K (K ⊗[k] B) a * n := by
    have heq : (ev a).comp c = AlgHom.id k K := by
      ext z
      exact (Polynomial.aeval (R := K) a).commutes z
    rw [hval]
    unfold r m
    rw [map_add, _root_.map_one, _root_.map_mul, changeCoefficients_scalar,
      ← AlgHom.comp_apply (changeCoefficients (ev a)), ← changeCoefficients_comp, heq,
      changeCoefficients_id]
    simp
  have h1 := polynomial_unit_one b σ x hx E u hu (by rw [eval_u]; simp)
  rw [eval_u, _root_.map_one, one_mul] at h1
  simpa using h1

end Langlands.BaseChange.Unitary
