import Langlands.Representation.Hecke.IwahoriDominantCentralizerContractionStatement
import Langlands.Geometry.Building.CocharacterUniformizerProof
import Langlands.Representation.Jacquet.StandardCasselmanUniformAsymptotics
import Langlands.Representation.Jacquet.StandardFixedVectorGeneration
import Langlands.Representation.Plancherel.RenardDominantValuation

/-! # Extending the minimal Iwahori basis clauses to the dominant centralizer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke

private theorem ambientConjugate_mul {H : Type u} [Group H] (g h : H) (s : Set H) :
    ambientConjugate (g * h) s = ambientConjugate g (ambientConjugate h s) := by
  simp only [ambientConjugate, Set.image_image, mul_inv_rev, mul_assoc]

private theorem ambientConjugate_eq_of_mem_normalizer {H : Type u} [Group H]
    {g : H} {Q : Subgroup H} (hg : g ∈ Subgroup.normalizer (Q : Set H)) :
    ambientConjugate g (Q : Set H) = (Q : Set H) := by
  change MulAut.conj g '' (Q : Set H) = (Q : Set H)
  exact Subgroup.mem_normalizer_iff_conj_image_eq.mp hg

set_option maxHeartbeats 600000 in
/-- The V.5.2 minimal basis member gives both radical contractions and
the Levi normalization on the whole dominant centralizer when the split
torus supplies every centralizer valuation. -/
theorem iwahoriDominantCentralizerContraction :
    IwahoriDominantCentralizerContractionStatement.{u} := by
  intro F _ _ _ _ G _ B ν x K _hν hK hfull hbasis
  have := B.isConnectedReductive.smooth
  obtain ⟨A, q, hA, _, hcon⟩ := hbasis
  let j := rationalPoints.map B.centralizer.j
  let s := rationalPoints.map B.centralizer.s
  let v := rationalCharacterValuation B.centralizer.Z
  let M := standardLeviPoints B.i ν ∅
  let N := standardUnipotentPoints B.i ν ∅
  let Nbar := standardOppositeUnipotentPoints B.i ν ∅
  let D := j '' parahoricDominantSet B ν
  have hconj (g : rationalPoints G) (hg : g ∈ D) :
      ambientConjugate g ((K ⊓ N : Subgroup _) : Set _) ⊆ (K ⊓ N : Subgroup _) ∧
      ambientConjugate g⁻¹ ((K ⊓ Nbar : Subgroup _) : Set _) ⊆ (K ⊓ Nbar : Subgroup _) ∧
      ambientConjugate g ((K ⊓ M : Subgroup _) : Set _) = (K ⊓ M : Subgroup _) := by
    obtain ⟨t, ht, rfl⟩ := hg
    have htv : v.rangeRestrict t ∈ splitValuationImage B.centralizer.s := by
      rw [hfull]
      exact Subgroup.mem_top _
    obtain ⟨p, hp⟩ := htv
    have hpv : v (s p) = v t := congrArg Subtype.val hp
    obtain ⟨c, hc, _⟩ := (CocharacterUniformizer.isUniformizerLatticeSection F B.S
      B.isMaximalSplitTorus.isSplitSubtorus.1).2.2 p
    let z := s (uniformizerSection B.S c)
    have hzv : v z = v t := by
      have hker := map_mem_rationalCommonNormKernel B.centralizer.s hc
      rw [← rationalCharacterValuation_ker, MonoidHom.mem_ker] at hker
      simp only [map_mul, map_inv] at hker
      change v (s p) * (v z)⁻¹ = 1 at hker
      exact (mul_inv_eq_one.mp hker).symm.trans hpv
    let u := z⁻¹ * t
    have hu : u ∈ rationalCommonNormKernel B.centralizer.Z := by
      rw [← rationalCharacterValuation_ker, MonoidHom.mem_ker]
      change v (z⁻¹ * t) = 1
      rw [map_mul, map_inv, hzv, inv_mul_cancel]
    have hzdom : z ∈ parahoricDominantSet B ν :=
      (dominantCentralizer_mem_iff_of_characterValuation_eq B.centralizer.s
        B.centralizer.bijective B.i ν hzv).mpr ht
    have hpair := (uniformizerSection_mem_dominant_iff B.centralizer.s
      B.centralizer.bijective B.i ν c.toAdd).mp hzdom
    have hcomp : j z = Aubert.General.uniformizerPowers B.i c := by
      let p := uniformizerSection B.S c
      calc
        j z = rationalPoints.map (B.centralizer.s ≫ B.centralizer.j) p := by
          change rationalPoints.map B.centralizer.j (rationalPoints.map B.centralizer.s p) = _
          simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
        _ = Aubert.General.uniformizerPowers B.i c :=
          congrArg (fun f : B.S.toGrp ⟶ G => rationalPoints.map f p) B.centralizer.comp_eq
    have hzch := uniformizerPowers_mem_standardComponentChambers B.isMaximalSplitTorus
      ⟨ν, isStandardCocharacter_empty_self B.i ν⟩ hA c.toAdd
      (by simp) (fun α hα => hpair α hα.1)
    rw [ofAdd_toAdd, ← hcomp] at hzch
    have hzM := hcon.1 (j z) hzch.1
    have hzN := hcon.2.1 (j z) hzch.2
    have huK := hK (B.isOmegaCompatible.map_mem_compactStabilizer hu x)
    have huLevi (w : cocharacterLattice B.S) : j u ∈ standardLeviPoints B.i w ∅ := by
      have h := map_mem_centralizerPoints B.centralizer.isRepresentedBy u
      rw [← torusCentralizer_carrier_base] at h
      exact torusCentralizer_le_standardLevi B.i w ∅ _ h
    have huM : j u ∈ Subgroup.normalizer (M : Set _) := M.le_normalizer (huLevi ν)
    have huN : j u ∈ Subgroup.normalizer (N : Set _) :=
      standardLeviPoints_le_normalizer_standardUnipotentPoints B.i ν ∅ (huLevi ν)
    have huNbar : j u ∈ Subgroup.normalizer (Nbar : Set _) := by
      simpa only [Nbar, standardOppositeUnipotentPoints, Set.image_empty] using
        standardLeviPoints_le_normalizer_standardUnipotentPoints B.i (-ν) ∅ (huLevi (-ν))
    have huNorm (Q : Subgroup (rationalPoints G))
        (huQ : j u ∈ Subgroup.normalizer (Q : Set _)) :
        j u ∈ Subgroup.normalizer ((K ⊓ Q : Subgroup _) : Set _) :=
      Subgroup.inf_normalizer_le_normalizer_inf ⟨huK, huQ⟩
    have htu : j t = j z * j u := by
      rw [← map_mul]
      exact congrArg j (mul_inv_cancel_left z t).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [htu, ambientConjugate_mul, ambientConjugate_eq_of_mem_normalizer (huNorm N huN)]
      exact hzN.1
    · rw [htu, mul_inv_rev, ambientConjugate_mul]
      calc
        _ ⊆ ambientConjugate (j u)⁻¹ ((K ⊓ Nbar : Subgroup _) : Set _) :=
          Set.image_mono hzN.2
        _ = _ := ambientConjugate_eq_of_mem_normalizer
          (Subgroup.inv_mem _ (huNorm Nbar huNbar))
    · rw [htu, ambientConjugate_mul, ambientConjugate_eq_of_mem_normalizer (huNorm M huM)]
      exact hzM
  exact ⟨fun g hg => ⟨(hconj g hg).1, (hconj g hg).2.1⟩, fun g hg => (hconj g hg).2.2⟩

end Langlands.Hecke
