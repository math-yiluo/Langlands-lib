import Langlands.Covering.KazhdanPatterson.KPEllipticLiftComparison
import Langlands.Covering.KazhdanPatterson.KPRegularPowerDensity
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.JacquetLanglands.LocalValueComparison

/-! # Uniqueness of the linear representation in the metaplectic correspondence -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands BaseChange HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private theorem equiv_of_common_values {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {π : Representation ℂ (GeneralLinear r F) W} {π' : Representation ℂ (GeneralLinear r F) W'}
    (hi : π.IsIrreducible) (hs : IsEssentiallySquareIntegrable π)
    (hi' : π'.IsIrreducible) (hs' : IsEssentiallySquareIntegrable π')
    (hv : ∀ x : GeneralLinear r F, IsRegularElliptic x → IsRegularSemisimple (x ^ n) →
      kpRootSumDiscriminant x.val ≠ 0 → ∃ b, HasCharacterValue π hs.isAdmissible x b ∧
        HasCharacterValue π' hs'.isAdmissible x b) : Nonempty (π.Equiv π') := by
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  have heq (f : SchwartzBruhat (GeneralLinear r F)) (hf : IsEllipticSupported f) :
      Character.distribution μ π hs.isAdmissible f = Character.distribution μ π' hs'.isAdmissible f := by
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro g hg
    have he := hf g hg
    obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hs.isAdmissible hi g he.1
    obtain ⟨b, hb⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π' hs'.isAdmissible hi' g he.1
    obtain ⟨U, hU, hgU, hu⟩ := ha μ
    obtain ⟨V, hV, hgV, hv'⟩ := hb μ
    obtain ⟨x, ⟨⟨hxU, hxV⟩, hx⟩, hp, hR⟩ := EllipticStar.exists_regular_power hn g
      (((hU.inter hV).inter (isOpen_regularElliptic F r)).mem_nhds ⟨⟨hgU, hgV⟩, he⟩)
    obtain ⟨z, h, h'⟩ := hv x hx hp hR
    have hza : z = a := (h μ).unique ⟨U, hU, hxU, hu⟩
    have hzb : z = b := (h' μ).unique ⟨V, hV, hxV, hv'⟩
    exact ⟨z, hza.symm ▸ ha μ, hzb.symm ▸ hb μ⟩
  obtain ⟨_, e⟩ := ellipticDiscreteTraceSeparation F r hr μ Unit (fun _ => W') W
    (fun _ => π') π (fun _ => hs'.isAdmissible) hs.isAdmissible (fun _ => hi') hi
    (fun _ => hs') hs (fun _ => 1)
    (fun f hf => by simpa only [Fintype.sum_unique, one_mul] using heq f hf)
  exact e

set_option maxHeartbeats 800000 in
/-- The linear representation in the character correspondence is unique up to equivalence. -/
theorem kpCharacterLiftLinearUniqueness : KPCharacterLiftLinearUniquenessStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε ω ωt _ hω _
    Q Rep L _ _ _ W _ _ π W' _ _ π' hi hs hχ hi' hs' hχ' hl hl'
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  have hw (a : rootsOfUnity n F) : ω a.val = 1 := by
    rw [← hω a.val]
    rw [← map_one ωt]
    apply congrArg ωt
    apply Subtype.ext
    change sectionMap G (scalar (a.val ^ n)) = 1
    rw [show a.val ^ n = 1 from a.property, map_one]
    rfl
  exact equiv_of_common_values (NeZero.ne n) hr hi hs hi' hs'
    (EllipticStar.common_value hζ hn hA hr K H c hH hG ε ω hw D hχ hχ' hl hl'
      hs.isAdmissible hs'.isAdmissible)

end Langlands.KazhdanPatterson
