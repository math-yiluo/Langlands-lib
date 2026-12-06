import Langlands.BaseChange.CyclicInductionSplitLevi
import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.SplitPlace

/-! # The phase of the cyclic induction factor over a split algebra -/

noncomputable section

namespace Langlands.BaseChange

open Module Langlands.JacquetLanglands
open scoped Fin.NatCast

universe u v

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {m d : ℕ} {σ : E ≃ₐ[F] E}

private theorem splitCoordinates_pow (e : E ≃ₐ[F] (Fin d → F))
    (he : ∀ z, e (σ z) = splitCyclicShift F d (e z)) (k : ℕ) (z : E) :
    e ((σ ^ k) z) = (splitCyclicShift F d ^ k) (e z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, he, ih]

private theorem splitResultantProduct_eval_zero (hm : 0 < m)
    {σ : E ≃ₐ[F] E} (e : E ≃ₐ[F] (Fin (d + 1) → F))
    (he : ∀ z, e (σ z) = splitCyclicShift F (d + 1) (e z)) (γ : GeneralLinear m E) :
    e (cyclicAlgebraResultantProduct σ (d + 1) γ) 0 =
      orderedPairProduct (fun i j : Fin (d + 1) =>
        Polynomial.resultant (cyclicInductionSplitLeviEquiv hm e γ i).val.charpoly
          (cyclicInductionSplitLeviEquiv hm e γ j).val.charpoly m m) := by
  let ev : E →+* F := (Pi.evalRingHom (fun _ : Fin (d + 1) => F) 0).comp e.toRingHom
  have hCoeff (i : Fin (d + 1)) :
      (entrywiseAut (σ ^ (i : ℕ)) m γ).val.map ev =
        (cyclicInductionSplitLeviEquiv hm e γ i).val := by
    ext a b
    change e ((σ ^ (i : ℕ)) (γ a b)) 0 = e (γ a b) i
    have hi : (Nat.cast i.val : Fin (d + 1)) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [splitCoordinates_pow e he, splitCyclicShift_pow_apply, finRotate_succ_pow_apply, zero_add, hi]
  change ev (cyclicAlgebraResultantProduct σ (d + 1) γ) = _
  simp only [cyclicAlgebraResultantProduct, orderedPairProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change ev (Polynomial.resultant (entrywiseAut (σ ^ (i : ℕ)) m γ).val.charpoly
    (entrywiseAut (σ ^ (j : ℕ)) m γ).val.charpoly m m) = _
  rw [← Polynomial.resultant_map_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map,
    hCoeff, hCoeff]

set_option maxHeartbeats 1500000 in
/-- The phase argument at a regular split element is a nonzero scalar of the
base field. The eigensign corrects the cyclic permutation of the resultants. -/
theorem exists_algebraInductionPhaseScalar_split (hm : 0 < m) (hσ : IsCyclicAlgebra σ d)
    (b : Basis (Fin d) F E) (e : E ≃ₐ[F] (Fin d → F))
    (he : ∀ z, e (σ z) = splitCyclicShift F d (e z))
    (e₀ : E) (he₀ : IsUnit e₀) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (γ : GeneralLinear m E) (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicAlgebraResultantProduct σ d γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hσ.pos.ne'
  let z := cyclicAlgebraResultantProduct σ (k + 1) γ
  let s := (-1 : E) ^ (m * (k + 1 - 1))
  have hs : s ^ 2 = 1 := by
    change ((-1 : E) ^ (m * (k + 1 - 1))) ^ 2 = 1
    rw [← pow_mul, Nat.mul_comm (m * (k + 1 - 1)) 2, pow_mul, neg_one_sq, one_pow]
  have hfixed : σ (e₀ * z) = e₀ * z := by
    rw [map_mul, hEig, cyclicAlgebraResultantProduct_map_generator hσ γ]
    change (s * e₀) * (s * z) = e₀ * z
    calc
      _ = s ^ 2 * (e₀ * z) := by ring
      _ = _ := by rw [hs, one_mul]
  obtain ⟨a, ha⟩ := hσ.2.2.2.2 (e₀ * z) hfixed
  refine ⟨Units.mk0 a ?_, ha⟩
  intro ha₀
  rw [ha₀, map_zero] at ha
  have hz : e z 0 ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_splitLevi hm e b
    let shape := cyclicInductionSplitBlockShape m (k + 1) hm
    let blocks := cyclicInductionSplitLeviEquiv hm e γ
    have hconj : x⁻¹ * algebraRestrictionEmbedding b m γ * x = shape.leviEmbedding F blocks := by
      rw [hx]
      change x⁻¹ * (x * shape.leviEmbedding F blocks * x⁻¹) * x = _
      group
    have hReg : IsRegularSemisimple (shape.leviEmbedding F blocks) :=
      hconj ▸ isRegularSemisimple_conj hγ x
    have hCop := pairwise_isCoprime_charpoly_of_isRegularSemisimple shape blocks hReg
    rw [show z = cyclicAlgebraResultantProduct σ (k + 1) γ from rfl,
      splitResultantProduct_eval_zero hm e he]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      Polynomial.resultant_ne_zero _ _ (hCop (Finset.mem_Ioi.mp hj).ne)
  let ev : E →+* F := (Pi.evalRingHom (fun _ : Fin (k + 1) => F) 0).comp e.toRingHom
  have hu : ev e₀ ≠ 0 := (he₀.map ev).ne_zero
  have hab := congrArg ev ha
  rw [map_zero, map_mul] at hab
  exact mul_ne_zero hu hz hab.symm

/-- For a trivial local character at a split place, the full transfer factor
is the positive relative parabolic factor. -/
theorem algebraInductionTransferFactor_splitLevi_of_trivial (hm : 0 < m)
    (hσ : IsCyclicAlgebra σ d) (b : Basis (Fin d) F E) (e : E ≃ₐ[F] (Fin d → F))
    (he : ∀ z, e (σ z) = splitCyclicShift F d (e z))
    (e₀ : E) (he₀ : IsUnit e₀) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (aF : F →* ℝ) (ha : ∀ t : F, 0 ≤ aF t) (κ : Fˣ →* Circle)
    (hκ : ∀ a, κ a = 1) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    algebraInductionTransferFactor aF b κ σ e₀ γ =
      (Real.sqrt (aF (relativeParabolicDiscriminant (cyclicInductionSplitBlockShape m d hm) F
        (cyclicInductionSplitLeviEquiv hm e γ))) : ℂ) := by
  classical
  obtain ⟨a, ha₀⟩ := exists_algebraInductionPhaseScalar_split hm hσ b e he e₀ he₀ hEig γ hγ
  rw [algebraInductionTransferFactor, algebraInductionDiscriminantRatio_splitLevi hm e aF ha b γ hγ]
  have h : ∃ t : Fˣ, algebraMap F E (t : F) = e₀ * cyclicAlgebraResultantProduct σ d γ := ⟨a, ha₀⟩
  change _ * (if hw : ∃ t : Fˣ, algebraMap F E (t : F) = e₀ * cyclicAlgebraResultantProduct σ d γ
    then (κ hw.choose : ℂ) else 0) = _
  rw [dite_eq_left h, hκ, Circle.coe_one, mul_one]

/-- The phase argument descends at each regular split element, and for
trivial character the transfer factor equals the relative parabolic factor. -/
def CyclicInductionSplitFactorStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [CommRing E] [Algebra F E]
    (m d : ℕ) (hm : 0 < m) (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ d →
    ∀ (b : Basis (Fin d) F E) (e : E ≃ₐ[F] (Fin d → F)),
    (∀ z, e (σ z) = splitCyclicShift F d (e z)) →
    ∀ (e₀ : E), IsUnit e₀ → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (γ : GeneralLinear m E), IsRegularSemisimple (algebraRestrictionEmbedding b m γ) →
      (∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicAlgebraResultantProduct σ d γ) ∧
      ∀ (aF : F →* ℝ), (∀ t : F, 0 ≤ aF t) → ∀ (κ : Fˣ →* Circle), (∀ a, κ a = 1) →
        algebraInductionTransferFactor aF b κ σ e₀ γ =
          (Real.sqrt (aF (relativeParabolicDiscriminant (cyclicInductionSplitBlockShape m d hm) F
            (cyclicInductionSplitLeviEquiv hm e γ))) : ℂ)

theorem cyclicInductionSplitFactor : CyclicInductionSplitFactorStatement.{u, v} := by
  intro F _ E _ _ m d hm σ hσ b e he e₀ he₀ hEig γ hγ
  refine ⟨exists_algebraInductionPhaseScalar_split hm hσ b e he e₀ he₀ hEig γ hγ, ?_⟩
  intro aF ha κ hκ
  exact algebraInductionTransferFactor_splitLevi_of_trivial hm hσ b e he e₀ he₀ hEig aF ha κ hκ γ hγ

end Langlands.BaseChange
