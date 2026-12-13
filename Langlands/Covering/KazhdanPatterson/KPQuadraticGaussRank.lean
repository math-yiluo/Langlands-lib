import Langlands.Covering.KazhdanPatterson.KPQuadraticGaussAverage
import Langlands.Covering.KazhdanPatterson.KPQuadraticGaussLift
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslate
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet

/-! # The square-class Gauss operator on an exceptional inducing representation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped commutatorElement
open QuadraticGauss

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear (1 + 1) F) (rootsOfUnity 2 F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity 2 F)}
  {g : σ.Extension}

local notation "Q" => Fˣ ⧸ MonoidHom.range (powMonoidHom (α := Fˣ) 2)
local notation "T̃" => leviPreimage (singletons (1 + 1)) σ

set_option maxHeartbeats 900000 in
private theorem rank_aux {V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype Q]
    (hn : ((2 : ℕ) : F) ≠ 0) (hζ : (primitiveRoots 2 F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity 2 F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hA : ∀ a : rootsOfUnity 2 F, a ^ 2 = 1)
    (hσ : ∀ t v : Fin (1 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ρ : Representation ℂ T̃ V) (hirr : ρ.IsIrreducible)
    (hC : ∀ t, ρ (leviCoefficientInclusion σ (singletons (1 + 1)) t) = (ε.val t : ℂ) • 1)
    (hz : ∀ z : Subgroup.center T̃, ∃ d : ℂ, ρ z.val = d • 1)
    (hg : projection σ g = permutation (1 + 1) F (simpleSwap (0 : Fin 1)))
    (ht : ∀ (y : Fˣ) (v : V), ρ (kpSimpleGaussTorus hn (0 : Fin 1) hg (y⁻¹ ^ 2)) v =
      (kpAbsoluteValueCharacter F y : ℂ) • ρ (kpSimpleGaussTorus hn (0 : Fin 1) hg 1) v)
    (G : Fˣ → ℂ) (h1 : G 1 = 1) (hm : ∀ a b, G (a * b) = G a * G b * (ε.val (H a b) : ℂ))
    (hs : ∀ a y, G (a * y ^ 2) = G a / (LocalField.residueNormalizedAbsoluteValue F y : ℂ))
    (rep : Q → Fˣ) (hr : ∀ q, (↑(rep q) : Q) = q) :
    Module.finrank ℂ (LinearMap.range (∑ q : Q, G (rep q) •
      ρ (kpSimpleGaussTorus hn (0 : Fin 1) hg (rep q)⁻¹))) ≤ 1 := by
  let γ := kpSimpleGaussTorus hn (0 : Fin 1) hg
  let C := leviCoefficientInclusion σ (singletons (1 + 1))
  let W := fun a : Fˣ => G a • ρ (lift hn hg a)
  have hskew := skew_of_hilbert hζ H hH
  have hW (a b : Fˣ) : W (a * b) = W a * W b := by
    unfold W
    rw [hm, lift_mul hn hg H c hA hσ hskew, map_mul ρ, map_mul ρ,
      hC (H a b)⁻¹, map_inv ε.val,
      Units.val_inv_eq_inv_val, mul_smul_comm, mul_one, smul_mul_assoc, smul_smul,
      mul_assoc (G a * G b), mul_inv_cancel₀ (Units.ne_zero _), mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul]
  have hsq (y : Fˣ) : W (y ^ 2) = 1 := by
    have hG := hs 1 y
    rw [one_mul, h1, ← kpAbsoluteValueCharacter_apply] at hG
    apply LinearMap.ext
    intro v
    unfold W lift
    rw [hG, ← inv_pow, map_mul ρ, LinearMap.smul_apply, Module.End.mul_apply, ht, map_smul,
      ← Module.End.mul_apply, ← map_mul ρ, inv_mul_cancel, map_one, smul_smul,
      div_mul_cancel₀ _ (Units.ne_zero _), one_smul]
  have hG (a : Fˣ) : G a ≠ 0 := by
    intro h
    have ht := hm a a⁻¹
    rw [mul_inv_cancel, h1, h, zero_mul, zero_mul] at ht
    exact one_ne_zero ht
  have hd (b : T̃) : (∃ a d, ρ b = (d : ℂ) • W a) ∨
      ∃ a d, (d : ℂ) ≠ 1 ∧ W a * ρ b = d • (ρ b * W a) := by
    by_cases h : ∀ a, H (torusUnits σ b 1 / torusUnits σ b 0) a = 1
    · left
      obtain ⟨y, hy⟩ := (forall_eq_one_iff_of_hilbert hζ H hH _).mp h
      obtain ⟨z, a, hb⟩ := central_mul_lift hn hg b y hy
      obtain ⟨d, hdz⟩ := hz z
      refine ⟨a, d / G a, ?_⟩
      unfold W
      rw [hb, map_mul, hdz, smul_mul_assoc, one_mul, smul_smul, div_mul_cancel₀ _ (hG a)]
    · right
      push Not at h
      obtain ⟨a, ha⟩ := h
      let t := H a (torusUnits σ b 1 / torusUnits σ b 0)
      refine ⟨a, (ε.val t : ℂ), ?_, ?_⟩
      · intro he
        have ht : t = 1 := ε.property (by rw [map_one]; exact Units.ext he)
        exact ha ((hskew a _).trans (show t⁻¹ = 1 by rw [ht, inv_one]))
      · have hb : lift hn hg a * b = C t * (b * lift hn hg a) := by
          rw [show C t = ⁅lift hn hg a, b⁆ from (commutator_lift hn hg H c hσ hskew a b).symm,
            commutatorElement_def]
          group
        unfold W
        rw [smul_mul_assoc, ← map_mul, hb, map_mul, hC, smul_mul_assoc, one_mul, map_mul,
          mul_smul_comm, smul_comm]
  have hsum : ρ (γ 1) * (∑ q : Q, W (rep q)) =
      ∑ q : Q, G (rep q) • ρ (γ (rep q)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold W lift γ
    rw [mul_smul_comm, ← map_mul, mul_inv_cancel_left]
  have hrank := QuadraticGauss.average ρ hirr
    W hW hsq hd rep hr (ρ (γ 1))
  rw [hsum] at hrank
  exact hrank

set_option maxHeartbeats 600000 in
/-- The weighted sum of the simple Gauss operators has rank at most one if the weights
satisfy the quadratic Weil factor product law and the inverse absolute value square law. -/
theorem kpQuadraticGauss_finrank_le_one [Fintype Q] (hn : ((2 : ℕ) : F) ≠ 0)
    (hζ : (primitiveRoots 2 F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity 2 F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hA : ∀ a : rootsOfUnity 2 F, a ^ 2 = 1)
    (hσ : ∀ t v : Fin (1 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hg : projection σ g = permutation (1 + 1) F (simpleSwap (0 : Fin 1)))
    (G : Fˣ → ℂ) (h1 : G 1 = 1) (hm : ∀ a b, G (a * b) = G a * G b * (ε.val (H a b) : ℂ))
    (hs : ∀ a y, G (a * y ^ 2) = G a / (LocalField.residueNormalizedAbsoluteValue F y : ℂ))
    (rep : Q → Fˣ) (hr : ∀ q, (↑(rep q) : Q) = q) :
    letI := D.topology
    Module.finrank ℂ (LinearMap.range (∑ q : Q, G (rep q) •
      P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn (0 : Fin 1) hg (rep q)⁻¹))) ≤ 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let ρ := P.torusRepresentation.obj.representation
  refine rank_aux (ε := ε) hn hζ H hH c hA hσ ρ (P.isIrreducible_torusRepresentation hn)
    ?_ ?_ hg ?_ G h1 hm hs rep hr
  · intro t
    apply LinearMap.ext
    intro v
    exact P.torusRepresentation.property t v
  · intro z
    refine ⟨(P.centralCharacter z : ℂ), ?_⟩
    apply LinearMap.ext
    exact P.torusRepresentation_apply_center z
  · intro y
    have ht := KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_pow_mul
      hn P hg H c hA hσ y⁻¹ 1
    have he : kpRootPowerCharacter σ H c 2 hA hσ P.centralCharacter
        (0 : Fin 1).succ (0 : Fin 1).castSucc y⁻¹ = kpAbsoluteValueCharacter F y := by
      rw [kpRootPowerCharacter_swap, hP (0 : Fin 1).castSucc (0 : Fin 1).succ rfl,
        MonoidHom.inv_apply, map_inv, inv_inv]
    rw [mul_one, he] at ht
    exact ht

end Langlands.KazhdanPatterson
