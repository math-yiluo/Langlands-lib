import Langlands.Endoscopy.Classification.LocalPrincipalMatrixNorm
import Langlands.BaseChange.LeviNormDescent
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Block coordinates for the radical action and translation -/

noncomputable section
open Topology
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GeneralLinear
universe u g m v r b

namespace MatrixNorm

variable {n : ℕ} {B : BlockShape n} {E : Type b} [Field E] {K : Type v} [Field K]

private theorem upper (f : E →+* K) {x : GeneralLinear n E} (hx : x ∈ B.unipotentSubgroup E) :
    Matrix.GeneralLinearGroup.map f x ∈ B.unipotentSubgroup K := by
  rw [B.mem_unipotentSubgroup_iff, B.mem_parabolic_iff] at hx ⊢
  constructor
  · intro i j a c h
    change f (x (B.index i a) (B.index j c)) = 0
    rw [hx.1 i j a c h, map_zero]
  · intro i a c
    change f (x (B.index i a) (B.index i c)) = _
    rw [hx.2, apply_ite f, map_zero, map_one]

private theorem diagonal (f : E →+* K) {x : GeneralLinear n E} (hx : x ∈ B.leviSubgroup E) :
    Matrix.GeneralLinearGroup.map f x ∈ B.leviSubgroup K := by
  rw [BaseChange.mem_leviSubgroup_iff_offBlock_eq_zero] at hx ⊢
  intro i j a c h
  change f (x (B.index i a) (B.index j c)) = 0
  rw [hx i j a c h, map_zero]

private theorem scalar (f : E →+* K) (a : Fin B.length → Eˣ) (c : Fin B.length → Kˣ)
    (h : ∀ i, Units.map f.toMonoidHom (a i) = c i) :
    Matrix.GeneralLinearGroup.map f (B.blockScalar E a) = B.blockScalar K c := by
  ext x y
  obtain ⟨⟨i,p⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j,q⟩,rfl⟩ := B.indexEquiv.surjective y
  change f (B.blockScalar E a (B.index i p) (B.index j q)) =
    B.blockScalar K c (B.index i p) (B.index j q)
  by_cases hij : i = j
  · subst j
    rw [B.blockScalar_apply_same, B.blockScalar_apply_same, apply_ite f, map_zero, ← h i]
    rfl
  · rw [B.blockScalar_apply_ne E a p q hij, B.blockScalar_apply_ne K c p q hij, map_zero]

variable {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    (D : Descent U θ I τ)

private theorem act (x : I.X) (u : D.chart.U) :
    (D.chart.adU x u).val = D.chart.i x * θ u.val * (D.chart.i x)⁻¹ := by
  rw [D.chart.restrict, D.inclusion]
  have h := (TwistedSpace.ofAut θ).right_eq_left_ad (D.chart.i x) u.val
  change D.chart.i x * θ u.val =
    (TwistedSpace.ofAut θ).ad (D.chart.i x) u.val * D.chart.i x at h
  rw [h, mul_inv_cancel_right]

private theorem iter (t : Bool) (ht : if t then Function.Involutive θ else θ = 1)
    (x : I.X) (u : D.chart.U) :
    ((D.chart.adU x)^[if t then 2 else 1] u).val =
      D.chart.i (matrixArgument t τ x) * u.val * (D.chart.i (matrixArgument t τ x))⁻¹ := by
  cases t with
  | false =>
    change (D.chart.adU x u).val = D.chart.i x * u.val * (D.chart.i x)⁻¹
    have h : θ = 1 := ht
    have hu : θ u.val = u.val := congrArg (fun σ : MulAut U.X => σ u.val) h
    rw [act, hu]
  | true =>
    have h : Function.Involutive θ := ht
    have he : D.chart.i (τ x) = θ (D.chart.i x) := by
      have e := D.chart.right 1 x
      change D.chart.j (1 * τ x) = D.chart.j 1 * θ (D.chart.i x) at e
      simpa only [one_mul, D.inclusion, map_one] using e
    change (D.chart.adU x (D.chart.adU x u)).val =
      D.chart.i (x * τ x) * u.val * (D.chart.i (x * τ x))⁻¹
    simp only [act, map_mul, map_inv, h u.val, he, mul_inv_rev, mul_assoc]

private theorem argument_mul (t : Bool) (z : Subgroup.center I.X)
    (hz : τ z.val = z.val) (x : I.X) (k : ℕ) :
    matrixArgument t τ (z.val ^ k * x) =
      matrixArgument t τ z.val ^ k * matrixArgument t τ x := by
  cases t with
  | false => rfl
  | true =>
    have he : Commute x z.val := Subgroup.mem_center_iff.mp z.property x
    simp only [matrixArgument, ite_true, map_mul, map_pow, hz, (Commute.refl z.val).mul_pow]
    rw [mul_assoc, ← mul_assoc x, (he.pow_right k).eq]
    simp only [mul_assoc]

end MatrixNorm

open MatrixNorm

set_option maxHeartbeats 700000 in
/-- The block embedding realizes the radical action and every central translate. -/
theorem matrixNormRay : MatrixNormRayStatement.{u,g,m,v,r,b} := by
  intro F _ _ G M _ _ α β U I θ τ D i L n B K _ J hJ A E _ _ _ ρ f t hρ hf hu hl ht hv
  let R : U.X →* (J → GeneralLinear n K) :=
    MonoidHom.pi fun j => (Matrix.GeneralLinearGroup.map (f j)).comp ρ.toMonoidHom
  have he : IsEmbedding R := by
    obtain ⟨j⟩ := hJ
    refine IsEmbedding.of_comp (g := fun g => g j) ?_ (continuous_apply j) ?_
    · exact continuous_pi fun l => (hf l).continuous.generalLinearGroup_map.comp ρ.continuous
    · exact (hf j).generalLinearGroup_map.comp hρ
  constructor
  · refine ⟨?_, ?_, if t then 2 else 1, R.comp D.chart.U.subtype, ?_,
      he.comp IsEmbedding.subtypeVal, ?_, ?_⟩
    · intro j
      simp_rw [hv]
      have hc : Continuous τ := by
        have h := D.chart.levi.continuous_right.comp
          (show Continuous (fun x : I.X => ((1 : I.X), x)) by fun_prop)
        change Continuous (fun x => 1 * τ x) at h
        simpa only [one_mul] using h
      apply (hf j).continuous.generalLinearGroup_map.comp
      apply ρ.continuous.comp
      apply D.chart.i.continuous.comp
      cases t
      · exact continuous_id
      · exact continuous_id.mul hc
    · intro j x
      rw [hv]
      exact diagonal _ (hl _)
    · split <;> decide
    · exact fun u j => upper (f j) (hu u.val u.property)
    · intro x u j
      dsimp only
      rw [hv]
      change Matrix.GeneralLinearGroup.map (f j)
        (ρ ((D.chart.adU x)^[if t then 2 else 1] u).val) = _
      rw [iter D t ht, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
      rfl
  · intro z c π w hz hc hπ k j x
    have hz' : Matrix.GeneralLinearGroup.map (f j) (ρ (D.chart.i (matrixArgument t τ z.val))) =
        B.blockScalar K (fun l => π ^ (2 * w l)) := by
      have hs : ρ (D.chart.i (matrixArgument t τ z.val)) =
          B.blockScalar E (fun l => if t then c l * c l else c l) := by
        cases t with
        | false => exact hc
        | true =>
          change ρ (D.chart.i (z.val * τ z.val)) = B.blockScalar E (c * c)
          rw [hz, map_mul, map_mul, hc, map_mul]
      rw [hs]
      exact scalar (f j) _ _ (hπ j)
    rw [hv, hv, argument_mul t z hz, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hz']

end Langlands.Endoscopy.Classification.PrincipalCuts
