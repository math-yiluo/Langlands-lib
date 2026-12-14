import Langlands.Covering.KazhdanPatterson.KPSphericalHeckeTransferProof
import Langlands.Covering.KazhdanPatterson.KPSplitBasisConstantTerms
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeComposite

/-! # The Kazhdan–Patterson orbital identities for spherical Hecke transfer -/

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.Iwasawa KTheory
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1200000 in
/-- Kazhdan–Patterson (1986), Proposition 5.1 and Corollary 5.4. -/
theorem kpHeckeIntegral : KPHeckeIntegralStatement := by
  intro F _ _ _ _ _ n _ hζ hn hn1 hA H hH r c hc ψ hψ G D hD ε χt χ hε hunr hχ
  constructor
  · intro T hT φ hφ a ha
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
      simp only [MonoidHom.inv_apply, hilbert_swap hζ hH x y, inv_inv, inv_mul_cancel]
    have hκ (b d : Fin r → Fˣ) : κ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew b d
    have hG (b d : Fin r → Fˣ) : G (diagonalUnits b, diagonalUnits d) = torusPairing H c b d := by
      change κ.pointwiseMul (determinantTwist H c) _ = _
      rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
        determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
        zpow_zero, mul_one, torusPairing_apply]
      rfl
    let δ := kpTwistedStarMap hn κ H c (diagonalUnits a)
    have hδ : projection G δ = diagonalUnits a ^ n := projection_kpTwistedStarMap hn κ H c _
    have hC : ∀ x ∈ glCentralizer (diagonalUnits a), Commute (sectionMap G x) δ := by
      intro x hx
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
      apply commute_kpTwistedStarMap_of_commute_projection
      rw [projection_sectionMap]
      exact hx
    have ht := kpSphericalHeckeTransfer F n hζ hn hn1 hA H hH r c hc ψ hψ D hD ε χt χ hε hunr hχ
    refine kpHeckeIntegralIdentity_transfer_of_basisConstantTerms G hn D hD χt χ a ha δ hδ hC T
      (fun b _ => ht.2.1 b) (fun b f ft hb => hT b f ft (fun _ _ hij => hb hij)) ?_ hφ
    intro b f ft hb hf hft
    have hi : Function.Injective (a ^ n) := (kp_isRegularSemisimple_diagonalUnits_iff (a ^ n)).1
      (by simpa only [map_pow] using ha)
    unfold δ
    rw [kpTwistedStarMap_diagonalUnits hn hζ hA κ H c hH hκ a hi]
    exact kpSplitBasisConstantTerms hD hζ hn1 hA H c hH hG ε χt χ hε hunr hχ a b f ft hb hf hft
  · intro hcoprime
    exact kpUnitHeckeComposite (r := r) hcoprime hn1 hn hζ H hH ε.val ε.property hA c hc ψ hψ
      D hD χt χ hε hχ

end Langlands.KazhdanPatterson
