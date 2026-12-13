import Langlands.Covering.KazhdanPatterson.KPInducedLiftAssembly
import Langlands.Covering.KazhdanPatterson.KPStarBlockCompatibilityProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCharacterProof
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaProof

/-! # Character lifting for an irreducible induced product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open BaseChange JacquetLanglands InducedLift
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem with_inputs (star : KPStarBlockCompatibilityStatement)
    (tensor : KPMetaplecticTensorCharacterStatement)
    (inductionFormula : KPCoverInducedCharacterFormulaStatement.{0, 0}) :
    KPInducedProductLiftStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T r B hB πt V _ _ ρ ω P W _ _ π
    hlift hprod heq
  let _ := (D r).topology
  have := (D r).isTopologicalGroup
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  intro hI hirr
  obtain ⟨m, τ, hτ, ⟨iso⟩⟩ := hprod
  obtain ⟨E⟩ := heq
  let κ := fun i : Fin B.length => K (B.size i)
  let p := localAmbientPowerPresentation B n κ H c (G r) m hA hB
  have hτAdm := IsGenuineMetaplecticTensorProduct.isAdmissible B n (G r) hn (D r) ε κ H c
    m hA (fun i => D (B.size i)) hB πt (fun i => (hlift i).2.2.2.choose) hτ
  have hQ := kpNormalizedInduction_isAdmissible (G r) (D r) hn ε B τ hτAdm
  let e := SmoothRep.equivOfIso ((genuineSmoothProperty (inl (G r)) ε).ι.mapIso iso)
  have hP := isAdmissible_of_equiv e hQ
  have hs (z : B.Levi F) (hz : IsRegularSemisimple ((B.leviEmbedding F z) ^ n)) :
      ∃ y : ∀ i, powerFactorPreimage B n κ H c i,
        (∀ i, (y i).val = kpTwistedStarMap hn (K (B.size i)) H c (z i)) ∧
          (p.projection y).val = kpTwistedStarMap hn (K r) H c (B.leviEmbedding F z) := by
    refine ⟨fun i => ⟨kpTwistedStarMap hn (κ i) H c (z i), ?_⟩, fun _ => rfl,
      (star F n hζ hn hA H hH c hc ψ hψ r B hB m z hz).symm⟩
    change projection (G (B.size i)) (kpTwistedStarMap hn (κ i) H c (z i)) ∈
      determinantPowerSubgroup n (B.size i) F
    rw [projection_kpTwistedStarMap, mem_determinantPowerSubgroup, map_pow]
    exact ⟨determinant (z i), rfl⟩
  have htensor := tensor F n hζ hn hA H hH c hc ψ hψ D ε r B hB m πt ω τ
    (fun i => (hlift i).1) hτ (fun i => (hlift i).2.2.2.choose) hτAdm
  have hind := inductionFormula F n hn r (hB.trans_le B.length_le) B (G r) (D r) ε τ hτAdm
  refine of_expansion hn K H c B ρ π D ε πt P (hB.trans_le B.length_le) E hlift hirr
    (ratio_blocks hn K H c B ε p hs) hI hP ?_
  intro x hx k g z hM hg A hA'
  apply (hasCharacterValue_iff_of_equivariant _ hQ _ hP e.toLinearEquiv
    (fun a v => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap a v) _ _).mp
  have hreg (j) : IsRegularSemisimple ((B.leviEmbedding F (z j)) ^ n) := by
    rw [← hg, pow_conjugate]
    exact isRegularSemisimple_conj hx (g j)
  choose y hy hy' using fun j => hs (z j) (hreg j)
  let w := fun j => (coveredLeviPowerEquiv B n (G r) (p.projection (y j))).val
  have hw (j) : (w j).val = (sectionMap (G r) (g j))⁻¹ *
      kpTwistedStarMap hn (K r) H c x * sectionMap (G r) (g j) := by
    rw [← kpTwistedStarMap_conj, hg]
    exact hy' j
  refine hind (x ^ n) hx (kpTwistedStarMap hn (K r) H c x) (projection_kpTwistedStarMap ..)
    k (fun j => z j ^ n) hM g (fun j => by rw [← pow_conjugate, hg, map_pow]) (fun j =>
      ((((∏ i, kpLocalDegreeFactor F (kpCenterDegree (B.size i) n c)) /
          kpLocalDegreeFactor F (kpCenterDegree r n c) : ℝ) : ℂ) * ∏ i, A j i)) ?_
  intro j
  convert htensor (y j) (A j) (fun i => by rw [hy]; exact (hA' j i).choose_spec) using 1
  exact Subtype.ext (hw j).symm

/-- Character lifting commutes with irreducible induced products. -/
theorem kpInducedProductLift : KPInducedProductLiftStatement :=
  with_inputs kpStarBlockCompatibility kpMetaplecticTensorCharacter
    kpCoverInducedCharacterFormula.{0, 0}

end Langlands.KazhdanPatterson
