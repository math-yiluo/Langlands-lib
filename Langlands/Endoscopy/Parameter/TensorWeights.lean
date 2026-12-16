import Langlands.Endoscopy.Parameter.TwistPairs
import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.VirtualRepresentation.ExactMackey

/-! # Jordan–Hölder factors in a product basis with a diagonal second factor -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation LocalKind
open scoped Classical
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Constituents of a continuous representation split over a finite product of coordinates. -/
theorem weilConstituents_pi {ι : Type*} [Fintype ι]
    (V : ContinuousObjects.{u,v} G) (W : ι → ContinuousObjects.{u,v} G)
    (e : V.val ≃ₗ[ℂ] ((r : ι) → (W r).val))
    (he : ∀ g v r, e (V.val.representation g v) r = (W r).val.representation g (e v r)) :
    weilConstituents V = ∑ r, weilConstituents (W r) := by
  have h : coefficients V = ∑ r, coefficients (W r) := by
    apply realizeExact_injective
    rw [map_sum]
    simp only [coefficients, realizeExact_seriesSum]
    exact Langlands.VirtualRepresentation.ExactGrothendieckGroup.ofRepresentation_eq_sum_of_equiv_pi
      V W e he
  apply Multiset.ext.mpr
  intro b
  apply Nat.cast_injective (R := ℤ)
  simp only [Multiset.count_sum', Nat.cast_sum, weilConstituents_count, h, Finsupp.finsetSum_apply]

variable {m n : ℕ}

/-- Group the coordinates in the product basis by the second index. -/
def tensorSlices (m n : ℕ) : (Fin (m * n) → ℂ) ≃ₗ[ℂ] (Fin n → Fin m → ℂ) where
  toFun v r i := v (finProdFinEquiv (i,r))
  invFun v k := v (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  left_inv v := by funext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  right_inv v := by funext r i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When the second factor acts diagonally, each of its weights contributes a twist
of the entire multiset of constituents of the first factor. -/
theorem matrixConstituents_tensor (σ : G →* ComplexGL (m * n)) (ρ : G →* ComplexGL m)
    (ξ : Fin n → G →ₜ* ℂˣ) (hσ : (matrixObject σ).IsContinuous)
    (hρ : (matrixObject ρ).IsContinuous)
    (h : ∀ (w : G) (i j : Fin m) (r s : Fin n),
      (σ w).val (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)) =
        (ρ w).val i j * (if r = s then (ξ r w : ℂ) else 0)) :
    matrixConstituents σ = ∑ r, (matrixConstituents ρ).map (twistBasisEquiv (ξ r)) := by
  let V : ContinuousObjects.{u,0} G := ⟨_, hρ⟩
  let U : ContinuousObjects.{u,0} G := ⟨_, hσ⟩
  have hU : matrixConstituents σ = weilConstituents U := dite_eq_left hσ
  have hV : matrixConstituents ρ = weilConstituents V := dite_eq_left hρ
  rw [hU, hV]
  simp_rw [← weilConstituents_twist]
  refine weilConstituents_pi U (fun r => twistContinuous (ξ r) V) (tensorSlices m n) ?_
  intro w v r
  change Fin (m * n) → ℂ at v
  funext i
  change (σ w).val.mulVec v (finProdFinEquiv (i,r)) =
    (ξ r w : ℂ) * (ρ w).val.mulVec (fun j => v (finProdFinEquiv (j,r))) i
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [h, mul_assoc, mul_left_comm]

end Langlands.Endoscopy.Parameter
