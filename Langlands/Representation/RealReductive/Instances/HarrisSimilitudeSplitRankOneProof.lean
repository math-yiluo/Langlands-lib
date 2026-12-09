import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeSplitRankOne
import Langlands.Representation.RealReductive.Instances.SplitRankOneLinearAlgebra

/-! # The split-rank bound for Harris similitudes -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura SimilitudeAmbient
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]

/-- In the Harris similitude group the Cartan split dimension exceeds the dimension
of the split center by at most one. -/
theorem harrisSimilitudeSplitRankOne :
    HarrisSimilitudeSplitRankOneStatement (E := E) (F := F) (A := A) := by
  classical
  intro n D Φ C
  let _ : Module.Finite ℚ A := D.finite_rat
  intro 𝔥 h𝔥 _
  let R := harrisSimilitude D C
  let S : Submodule ℝ R.lieAlgebra := 𝔥.toSubmodule ⊓ R.pSpace
  let e := C.realMatrixEquiv D.totallyRealBasis
  let centered : SimilitudeAmbient A →ₗ[ℝ] ℝ ⊗[ℚ] A :=
    fst.toLinearMap - (1 / 2 : ℝ) • ((Algebra.linearMap ℝ _).comp snd.toLinearMap)
  have hc (X : SimilitudeAmbient A) :
      centered X = fst X - algebraMap ℝ _ (snd X / 2) := by
    change fst X - (1 / 2 : ℝ) • algebraMap ℝ _ (snd X) = _
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul]
    rw [one_div, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv]
  let f : S →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.proj C.distinguished).comp
      (e.toLinearMap.comp (centered.comp (R.lieAlgebra.toSubmodule.subtype.comp S.subtype)))
  have hmatrix (X : S) (τ : E →+* ℝ) :
      let Y := e (centered (X.1 : SimilitudeAmbient A)) τ
      let J := signatureMatrix n (if τ = C.distinguished then n - 1 else n)
      Y.IsHermitian ∧ Y + J * Y * J = 0 := by
    let x := fst (X.1 : SimilitudeAmbient A)
    let r := snd (X.1 : SimilitudeAmbient A)
    let σ := D.rationalInvolution.baseChange ℝ
    let Y := e (centered (X.1 : SimilitudeAmbient A))
    have ht : x + σ x = algebraMap ℝ (ℝ ⊗[ℚ] A) r :=
      (Bridge.mem_similitudeReal_lieAlgebra_iff D.rationalInvolution
        (D.realPositiveKottwitzHom C)).mp X.1.2
    have hskew : centered (X.1 : SimilitudeAmbient A) +
        σ (centered (X.1 : SimilitudeAmbient A)) = 0 := by
      rw [hc, map_sub, AlgebraInvolution.apply_algebraMap]
      change x - algebraMap ℝ _ (r / 2) + (σ x - algebraMap ℝ _ (r / 2)) = 0
      rw [sub_add_sub_comm, ht, ← map_add, show r / 2 + r / 2 = r by ring, sub_self]
    have hdag := congrArg (fst (A := A)) (R.mem_pSpace.mp X.2.2)
    change (D.realPositiveKottwitzHom C).val.twist x = x at hdag
    rw [D.realPositiveKottwitzHom_val, AlgebraInvolution.ComplexHom.twist_conj] at hdag
    have hx : star (e x) = e x := by
      calc
        star (e x) = e ((D.realComplexHom C).twist x) :=
          (C.realComplexHom_twist_matrix D.totallyRealBasis x).symm
        _ = e x := congrArg e hdag
    have hY : star Y = Y := by
      change star (e (centered (X.1 : SimilitudeAmbient A))) = _
      simp only [Y, hc, map_sub, AlgEquiv.commutes, star_sub, ← algebraMap_star_comm,
        star_trivial, show fst (X.1 : SimilitudeAmbient A) = x from rfl, hx]
    have hYτ : (Y τ).IsHermitian := congrFun hY τ
    have he := congrArg e hskew
    rw [map_add, map_zero] at he
    change Y + C.realMatrixEquiv D.totallyRealBasis
      (D.toSecondKindInvolution.rationalInvolution.baseChange ℝ
        (centered (X.1 : SimilitudeAmbient A))) = 0 at he
    rw [C.realMatrixEquiv_involution] at he
    have hτ := congrFun he τ
    let J := signatureMatrix n (if τ = C.distinguished then n - 1 else n)
    change Y τ + J * star (Y τ) * J = 0 at hτ
    rw [show star (Y τ) = Y τ from hYτ] at hτ
    exact ⟨hYτ, hτ⟩
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    have hn := C.rank_gt_one
    apply finrank_le_one_of_commuting_signature (p := n - 1) (Or.inr (by omega))
    · rintro _ ⟨X, rfl⟩
      rw [show f X = e (centered (X.1 : SimilitudeAmbient A)) C.distinguished from rfl]
      simpa only [ite_eq_left rfl, ite_true] using hmatrix X C.distinguished
    · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      have hXY := (R.commute_of_mem_cartan_of_mem_pSpace h𝔥 X.2.1 X.2.2 Y.2.1).map fst
      have hcent : Commute (centered (X.1 : SimilitudeAmbient A))
          (centered (Y.1 : SimilitudeAmbient A)) := by
        rw [hc, hc]
        exact (hXY.sub_right (Algebra.commutes _ _).symm).sub_left (Algebra.commutes _ _)
      exact congrFun (hcent.map e).eq C.distinguished
  have hker (X : S) (hX : X ∈ LinearMap.ker f) : X.1 ∈ R.lieSplitComponent := by
    have he : e (centered (X.1 : SimilitudeAmbient A)) = 0 := by
      funext τ
      by_cases hτ : τ = C.distinguished
      · subst τ
        exact LinearMap.mem_ker.mp hX
      · have ht := (hmatrix X τ).2
        simp only [ite_eq_right hτ] at ht
        exact matrix_eq_zero_of_definite_signature (Or.inr le_rfl) ht
    have hz : centered (X.1 : SimilitudeAmbient A) = 0 :=
      e.injective (he.trans e.map_zero.symm)
    have hx := sub_eq_zero.mp ((hc _).symm.trans hz)
    refine R.mem_lieSplitComponent_iff_commute.mpr ⟨R.mem_pSpace.mp X.2.2, fun Y => ?_⟩
    apply SimilitudeAmbient.ext
    · simp only [map_mul, hx]
      exact Algebra.commutes _ _
    · exact mul_comm _ _
  let k : (LinearMap.ker f) →ₗ[ℝ] R.lieSplitComponent :=
    (S.subtype.comp (LinearMap.ker f).subtype).codRestrict R.lieSplitComponent
      (fun X => hker X.1 X.2)
  have hk : Function.Injective k := by
    intro X Y h
    have he := congrArg (fun Z : R.lieSplitComponent => (Z : R.lieAlgebra)) h
    exact Subtype.ext (Subtype.ext he)
  have hkerdim := LinearMap.finrank_le_finrank_of_injective hk
  have hrank := f.finrank_range_add_finrank_ker
  change Module.finrank ℝ S - Module.finrank ℝ R.lieSplitComponent ≤ 1
  omega

end Langlands.RealReductive
