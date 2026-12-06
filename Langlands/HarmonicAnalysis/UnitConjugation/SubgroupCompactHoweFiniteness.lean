import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessProof
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierRegularity

/-! # Compact-support Howe finiteness for large subgroups -/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation Set Metric
open Hecke.TestFunction (pullback pullback_apply)

universe u v

section Normed

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [ProperSpace A]
  [IsUltrametricDist A]

private theorem finiteDimensional_supported_restrict_of_conic
    (Γ : Subgroup Aˣ) {ω : Set A} (hω : IsCompact ω)
    (M : AddSubgroup A) (hMo : IsOpen (M : Set A)) (hMc : IsCompact (M : Set A))
    {δ : ℝ} (hδ : 0 < δ)
    (hConic : ∀ b > (0 : ℝ), FiniteDimensional ℂ
      ((subgroupVanishingOnLatticeCosets Γ M hMo hMc
        {x : A | b < ‖x‖ ∧ x ∉ characteristicCone F δ}).map (restrictToLatticeTests M))) :
    FiniteDimensional ℂ ((subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests M)) := by
  classical
  let χ : A → ℝ := fun x => characteristicSize F x
  have hχ : Continuous χ := continuous_subtype_val.comp continuous_characteristicSize
  obtain ⟨C, hC⟩ := hω.exists_bound_of_continuousOn hχ.continuousOn
  have hsize : closure (conjugationSaturation ω) ⊆ {x | χ x ≤ C} := by
    apply closure_minimal _ (isClosed_le hχ continuous_const)
    intro x hx
    obtain ⟨g, y, hy, rfl⟩ := mem_conjugationSaturation_iff.mp hx
    change χ (conjugationHomeomorph g y) ≤ C
    dsimp only [χ]
    rw [characteristicSize_conjugation]
    exact (le_abs_self _).trans (hC y hy)
  obtain ⟨d, hd⟩ := NormedField.exists_one_lt_norm F
  obtain ⟨b, hb, hMove⟩ := largeCharacteristicCoset d δ hd hδ M hMc
  let β := max b (C / δ)
  let B : Set A := {x | β < ‖x‖ ∧ x ∉ characteristicCone F δ}
  have hsub : subgroupInvariantSupportedIn Γ ω ≤
      subgroupVanishingOnLatticeCosets Γ M hMo hMc B := by
    intro T hT
    obtain ⟨hInv, hSupp⟩ := (mem_subgroupInvariantSupportedIn_iff Γ ω T).mp hT
    refine (mem_subgroupVanishingOnLatticeCosets Γ M hMo hMc B T).mpr ⟨hInv, ?_⟩
    intro x hx
    apply hSupp
    intro y hy
    rw [latticeCosetTest_apply_eq]
    split_ifs with hdiff
    · exfalso
      have hxy : x + (y - x) = y := by abel
      have heq := (hMove x ((le_max_left _ _).trans_lt hx.1) hx.2 (y - x) hdiff).2
      rw [hxy] at heq
      have hlt : C < δ * ‖x‖ := by
        rw [mul_comm]
        exact (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hx.1)
      have hlarge : C < (characteristicSize F x : ℝ) := hlt.trans_le (not_lt.mp hx.2)
      rw [← heq] at hlarge
      exact (not_lt_of_ge (show χ y ≤ C from hsize hy)) hlarge
    · rfl
  have := hConic β (hb.trans_le (le_max_left _ _))
  exact FiniteDimensional.of_injective _
    (Submodule.inclusion_injective (Submodule.map_mono (f := restrictToLatticeTests M) hsub))

omit [CompleteSpace F] [IsUltrametricDist F] [FiniteDimensional F A] [ProperSpace A]
  [IsUltrametricDist A] in
private theorem pushforward_smul_mem_subgroupInvariantSupportedIn
    (Γ : Subgroup Aˣ) (a : Fˣ) {ω : Set A} {T : Distribution A}
    (hT : T ∈ subgroupInvariantSupportedIn Γ ω) :
    Distribution.pushforward (Homeomorph.smul a : A ≃ₜ A) T ∈
      subgroupInvariantSupportedIn Γ ((Homeomorph.smul a : A ≃ₜ A) '' ω) := by
  let E : A ≃ₜ A := Homeomorph.smul a
  have hE (g : Aˣ) (x : A) : E (conjugationHomeomorph g x) = conjugationHomeomorph g (E x) := by
    change (a : F) • ((g : A) * x * ((g⁻¹ : Aˣ) : A)) = (g : A) * ((a : F) • x) * ((g⁻¹ : Aˣ) : A)
    rw [mul_smul_comm, smul_mul_assoc]
  obtain ⟨hInv, hSupp⟩ := (mem_subgroupInvariantSupportedIn_iff Γ ω T).mp hT
  refine (mem_subgroupInvariantSupportedIn_iff Γ (E '' ω) _).mpr ⟨?_, ?_⟩
  · apply (isSubgroupConjugationInvariant_iff Γ _).mpr
    intro g hg f
    change T (pullback E (pullback (conjugationHomeomorph g) f)) = T (pullback E f)
    have heq : pullback E (pullback (conjugationHomeomorph g) f) =
        pullback (conjugationHomeomorph g) (pullback E f) := by
      ext x
      simp only [pullback_apply, hE]
    rw [heq]
    exact (isSubgroupConjugationInvariant_iff Γ T).mp hInv g hg _
  · intro f hf
    apply hSupp
    intro x hx
    apply hf
    apply (closure_minimal _ (isClosed_closure.preimage E.continuous) hx :
      E x ∈ closure (conjugationSaturation (E '' ω)))
    intro y hy
    obtain ⟨g, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp hy
    change E (conjugationHomeomorph g z) ∈ closure (conjugationSaturation (E '' ω))
    rw [hE]
    exact subset_closure (conjugationHomeomorph_mem_conjugationSaturation g (mem_image_of_mem E hz))

private theorem finiteDimensional_supported_restrict
    (Γ : Subgroup Aˣ) (hConic : SubgroupCharacteristicConicFiniteness Γ F)
    {ω : Set A} (hω : IsCompact ω) (L : AddSubgroup A) (hLo : IsOpen (L : Set A)) :
    FiniteDimensional ℂ ((subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests L)) := by
  obtain ⟨δ, hδ, hConic⟩ := hConic
  let L₀ := IsUltrametricDist.closedBall_openAddSubgroup A (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨M, hMo, hMc, _, hM⟩ := hConic L₀.toAddSubgroup L₀.isOpen (isCompact_closedBall _ _)
  obtain ⟨ε, hε, hL⟩ := Metric.mem_nhds_iff.mp (hLo.mem_nhds L.zero_mem)
  obtain ⟨C, hC⟩ := hMc.exists_bound_of_continuousOn continuous_id.continuousOn
  have hCpos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c, hc, hsmall⟩ := NormedField.exists_norm_lt F (div_pos hε hCpos)
  let a := Units.mk0 c (norm_pos_iff.mp hc)
  let E : A ≃ₜ A := Homeomorph.smul a
  have hEM : ∀ m ∈ M, E m ∈ L := by
    intro m hm
    apply hL
    rw [mem_ball, dist_zero_right, show E m = c • m from rfl, norm_smul]
    exact (mul_le_mul_of_nonneg_left ((hC m hm).trans (le_max_right _ _)) (norm_nonneg c)).trans_lt
      ((lt_div_iff₀ hCpos).mp hsmall)
  let P : latticeInvariantTests L →ₗ[ℂ] latticeInvariantTests M :=
    ((pullback E).toLinearMap.comp (latticeInvariantTests L).subtype).codRestrict _ (by
      intro f m hm x
      change f.val (E (x + m)) = f.val (E x)
      have hAdd : E (x + m) = E x + E m := smul_add c x m
      rw [hAdd]
      exact f.property (E m) (hEM m hm) (E x))
  let ω' := E.symm '' ω
  have := finiteDimensional_supported_restrict_of_conic Γ (hω.image E.symm.continuous) M hMo hMc hδ hM
  let W := (subgroupInvariantSupportedIn Γ ω').map (restrictToLatticeTests M)
  have hsub : (subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests L) ≤ W.map P.dualMap := by
    rintro _ ⟨T, hT, rfl⟩
    let T' := Distribution.pushforward E.symm T
    have hT' : T' ∈ subgroupInvariantSupportedIn Γ ω' :=
      pushforward_smul_mem_subgroupInvariantSupportedIn Γ a⁻¹ hT
    refine ⟨restrictToLatticeTests M T', ⟨T', hT', rfl⟩, ?_⟩
    ext f
    change T (pullback E.symm (pullback E f.val)) = T f.val
    congr 1
    ext x
    simp only [pullback_apply, E.apply_symm_apply]
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective hsub)

end Normed

/-- Conic finiteness for large subgroups implies compact-support Howe finiteness. -/
def SubgroupCompactHoweFinitenessFromConicStatement : Prop :=
  LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v} →
    SubgroupCompactHoweFinitenessStatement.{u, v}

theorem subgroupCompactHoweFinitenessFromConic :
    SubgroupCompactHoweFinitenessFromConicStatement.{u, v} := by
  intro hConic F _ _ _ _ _ A _ _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  let : IsUltrametricDist A := BaseChange.finiteAlgebraNormedRing_ultrametric F A
  let : ProperSpace A := FiniteDimensional.proper F A
  intro Γ hΓ hIndex hcomm ω hω L hLo
  exact finiteDimensional_supported_restrict Γ (hConic F A Γ hΓ hIndex hcomm) hω L hLo

theorem subgroupCompactHoweFiniteness : SubgroupCompactHoweFinitenessStatement.{u, v} :=
  subgroupCompactHoweFinitenessFromConic localAlgebraSubgroupCharacteristicConicFiniteness

end Langlands.HarmonicAnalysis
