import Langlands.Covering.KazhdanPatterson.KPTameFactorStarSign
import Langlands.Covering.KazhdanPatterson.KPTameEllipticCharacterSign
import Langlands.Covering.KazhdanPatterson.KPTameEllipticRestriction
import Langlands.Covering.KazhdanPatterson.KPTamePrincipalMatching
import Langlands.Covering.KazhdanPatterson.KPTameTransferData
import Langlands.Covering.KazhdanPatterson.KPTameTransferFactorTwo

/-! # Reduction of tame unit transfer to cyclic induction at principal units -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open GeneralLinearGroup (integralSubgroup)
open ValuativeRel KTheory BaseChange LocalField LocalClassField CharZeroLocalField JacquetLanglands
open scoped Classical

local notation "Δ" => kpWeylDiscriminantFactor

/-- Tame transfer follows from cyclic induction at elliptic principal units. -/
def KPTameCyclicReduction : Prop :=
  (∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F], KPTameCyclicUnit F) →
    KPUnitHeckeUnrestrictedStatement

set_option maxHeartbeats 1600000 in
theorem kpUnitHeckeUnrestricted_of_tameCyclicUnit : KPTameCyclicReduction := by
  intro hfl
  apply kpUnitHeckeUnrestricted_of_nonsplit
  intro F _ _ _ _ _ n _ hn hζ
  apply kpTameEllipticReduction hn hζ
  apply kpTameEllipticUnit_of_character hn hζ
  intro r hr g s u x hj hs hu hg hgn hur hx hv hxns χ hk hχ
  let P := fun (r : ℕ) (g u : GeneralLinear r F) =>
    ∀ hR : Even χ.ker.index → kpRootSumDiscriminant g.val ≠ 0,
      RelativeUnitComparison (integralSubgroup (Fin r) (valuation F).integer) g u
        (χ.comp determinant) ((Δ u : ℂ) *
          (if he : Even χ.ker.index then (χ (Units.mk0 _ (hR he)) : ℂ) else 1)) (Δ g)
  refine kpTameEllipticRestriction hζ x P ?_ ?_ r hr g s u hj hs hu hg hgn hur hx
  · intro r g u k hk' h hR
    have hdet : χ (determinant k) = 1 := hχ _ ((mem_unitGroup_iff_valuation _).1
      ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup _ hk')))
    have hD := kpRootSumDiscriminant_conj k⁻¹ g
    have hU := kpWeylDiscriminantFactor_conj k⁻¹ u
    have hG := kpWeylDiscriminantFactor_conj k⁻¹ g
    simp only [inv_inv] at hD hU hG
    have h' := kpRelativeUnitConjugation _ _ _ _ _ _ _ (h (fun he => hD.symm ▸ hR he))
    simp only [MonoidHom.comp_apply, hdet, Units.val_one, mul_one, hU, hG] at h'
    convert h' using 2
    split
    · exact congrArg (fun t => (χ t : ℂ)) (Units.ext hD.symm)
    · rfl
  · intro E _ _ _ _ _ _ _ hrad hπ y hy hyx a hva hya d b hb m hm z hz s u g hj hs hg _ hur he hR
    obtain ⟨e,he,heK⟩ := he
    obtain ⟨hkE,hi,κ,σ,hχκ,hκ,hσ,heig⟩ := kpTameTransferData hζ x (y : E) hyx hrad hπ χ hk
    obtain ⟨e₀,hv0,hσe⟩ := heig m
    rw [kpTameTransferFactorTwo hn hζ x hv y hy hyx b z hz hj hg hur σ hσ e₀ hv0 hσe κ χ hχκ hkE hi hχ hR]
    exact kpTamePrincipalMatching (hfl F) hn hζ x hxns hrad hπ y hy hyx a hva hya b hb hm z hz
      σ hσ κ hκ χ hχκ e₀ hv0 hσe hj hs hg hur e he heK

end Langlands.KazhdanPatterson
