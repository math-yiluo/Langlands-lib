import Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierRegularity

/-! # Subgroup Fourier regularity from Howe finiteness and regular orbital density -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory Function UnitConjugation QuotientIntegration FourierRegularityReduction
open Langlands.Whittaker.BruhatCompatibleSupport (clopenCutoff clopenCutoff_apply_of_mem)

universe u v

/-- The subgroup form of Fourier regularity follows from compact-support Howe finiteness,
regular orbital density for the subgroups, and the conjugation domain theorem. -/
def LieAlgebraSubgroupFourierRegularityReductionStatement : Prop :=
  SubgroupCompactHoweFinitenessStatement.{u, v} →
    LieAlgebraSubgroupRegularOrbitalDensityStatement.{u, v} →
      LieAlgebraConjugationDomainStatement.{u, v} →
        LieAlgebraSubgroupFourierRegularityStatement.{u, v}

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

private def regularSubgroupOrbitals (Γ : Subgroup Aˣ) (D : Set A) : Set (Distribution A) :=
  {R | ∃ X ∈ regularSet F A, X ∈ D ∧
    ∃ (_ : MeasurableSpace (LeftQuotient (conjugationCentralizer X)))
      (_ : BorelSpace (LeftQuotient (conjugationCentralizer X)))
      (μG : Measure Aˣ) (_ : μG.IsHaarMeasure)
      (μH : Measure (conjugationCentralizer X)) (_ : μH.IsHaarMeasure)
      (_ : μH.IsMulRightInvariant)
      (ν : Measure (LeftQuotient (conjugationCentralizer X)))
      (_ : IsCompatible (conjugationCentralizer X) μG μH ν)
      (hconv : OrbitalIntegralConverges X ν), R = subgroupOrbitalDistribution X Γ ν hconv}

private theorem exists_mem_span_regularSubgroupOrbitals_eq
    (hHowe : SubgroupCompactHoweFinitenessStatement.{u, v})
    (hDens : LieAlgebraSubgroupRegularOrbitalDensityStatement.{u, v})
    (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ)) (hfin : Γ.FiniteIndex)
    (hcomm : commutator Aˣ ≤ Γ)
    {ω ω₀ D : Set A} (hω₀ : IsCompact ω₀) (hD : IsClopen D)
    (hinv : ∀ (u : Aˣ), ∀ X ∈ D, conjugationHomeomorph u X ∈ D) (hωD : ω ⊆ D)
    (hDω₀ : D ⊆ conjugationSaturation ω₀) (L : AddSubgroup A) (hL : IsOpen (L : Set A))
    (T : Distribution A) (hT : T ∈ subgroupInvariantSupportedIn Γ ω) :
    ∃ R ∈ Submodule.span ℂ (regularSubgroupOrbitals F Γ D),
      ∀ f ∈ latticeInvariantTests L, T f = R f := by
  have : Γ.Normal := Subgroup.Normal.of_commutator_le Aˣ hcomm
  let W := (subgroupInvariantSupportedIn Γ ω₀).map (restrictToLatticeTests L)
  have : FiniteDimensional ℂ W := hHowe F A Γ hΓ hfin hcomm ω₀ hω₀ L hL
  let S := (Submodule.span ℂ (regularSubgroupOrbitals F Γ D)).map (restrictToLatticeTests L)
  have hSW : S ≤ W := by
    refine Submodule.map_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨X, -, hXD, _, _, μG, _, μH, _, _, ν, hcompat, hconv, rfl⟩
    obtain ⟨hInv, hSupp⟩ :=
      (mem_subgroupInvariantSupportedIn_iff Γ {X} _).mp
        (subgroupOrbitalDistribution_mem_subgroupInvariantSupportedIn_of_isCompatible
          X Γ hΓ μG μH ν hcompat hconv)
    refine (mem_subgroupInvariantSupportedIn_iff Γ ω₀ _).mpr ⟨hInv, fun f hf => hSupp f ?_⟩
    exact fun y hy => hf y (closure_mono (conjugationSaturation_singleton_subset (hDω₀ hXD)) hy)
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSW
  obtain ⟨hInv, hSupp⟩ := (mem_subgroupInvariantSupportedIn_iff Γ ω T).mp hT
  have hcut (f : SchwartzBruhat A) : T (clopenCutoff hD f) = T f := by
    have hsub := closure_minimal (conjugationSaturation_subset_of_invariant hinv hωD) hD.isClosed
    have h := hSupp (f - clopenCutoff hD f) (by
      intro y hy
      change f y - clopenCutoff hD f y = 0
      rw [clopenCutoff_apply_of_mem hD f (hsub hy), sub_self])
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hjT : restrictToLatticeTests L T ∈ S := by
    by_contra hnot
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℂ)
      (V := latticeInvariantTests L) (W := S), Submodule.mem_dualAnnihilator] at hnot
    push Not at hnot
    obtain ⟨g, hg, hTg⟩ := hnot
    apply hTg
    rw [restrictToLatticeTests_apply, ← hcut]
    refine hDens F A Γ hΓ hfin hcomm (clopenCutoff hD g.1) ?_ T hInv
    intro X hX _ _ μG _ μH _ _ ν hcompat hconv
    have hconv' : OrbitalIntegralConverges X (ν.restrict (subgroupOrbitCell (conjugationCentralizer X) Γ)) :=
      fun f => (hconv f).restrict
    by_cases hXD : X ∈ D
    · have hmem : subgroupOrbitalDistribution X Γ ν hconv ∈ regularSubgroupOrbitals F Γ D :=
        ⟨X, hX, hXD, _, inferInstance, μG, inferInstance, μH, inferInstance, inferInstance, ν,
          hcompat, hconv, rfl⟩
      have heq := orbitalDistribution_clopenCutoff_of_mem hD hinv hXD _ hconv' g.1
      rw [show subgroupOrbitalDistribution X Γ ν hconv (clopenCutoff hD g.1) =
          subgroupOrbitalDistribution X Γ ν hconv g.1 from heq]
      exact (Submodule.mem_dualCoannihilator g).1 hg _
        (Submodule.mem_map_of_mem (Submodule.subset_span hmem))
    · exact orbitalDistribution_clopenCutoff_of_notMem hD hinv hXD _ hconv' _
  obtain ⟨R, hR, hRT⟩ := Submodule.mem_map.1 hjT
  exact ⟨R, hR, fun f hf => (LinearMap.congr_fun hRT ⟨f, hf⟩).symm⟩

variable [MeasurableSpace A] [BorelSpace A]

private theorem exists_density_of_mem_span_regularSubgroupOrbitals
    (hHowe : SubgroupCompactHoweFinitenessStatement.{u, v})
    (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ)) (hfin : Γ.FiniteIndex)
    (hcomm : commutator Aˣ ≤ Γ)
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) {D : Set A} {R : Distribution A}
    (hR : R ∈ Submodule.span ℂ (regularSubgroupOrbitals F Γ D)) :
    ∃ Θ : A → ℂ, LocallyIntegrable Θ μ.measure ∧ ∀ f : SchwartzBruhat A,
      distributionFourier ψ hB.isSymm hB.nondegenerate μ R f = ∫ Y, Θ Y * f Y ∂μ.measure := by
  have := t2Space_of_finiteDimensional F A
  induction hR using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨X, hX, -, _, _, μG, _, μH, _, _, ν, hcompat, hconv, rfl⟩ := hR
    exact subgroupOrbitalFourierRegularityFromHowe hHowe F A X hX Γ hΓ hfin hcomm
      ψ B hB μ μG μH ν hcompat hconv
  | zero =>
    exact ⟨0, locallyIntegrable_zero, fun f => by simp⟩
  | add R₁ R₂ _ _ ih₁ ih₂ =>
    obtain ⟨Θ₁, h₁, e₁⟩ := ih₁
    obtain ⟨Θ₂, h₂, e₂⟩ := ih₂
    refine ⟨Θ₁ + Θ₂, h₁.add h₂, fun f => ?_⟩
    have i₁ := h₁.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
    have i₂ := h₂.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
    simp only [smul_eq_mul] at i₁ i₂
    rw [map_add, LinearMap.add_apply, e₁, e₂, ← integral_add i₁ i₂]
    congr 1
    funext Y
    simp only [Pi.add_apply, add_mul]
  | smul c R _ ih =>
    obtain ⟨Θ, h, e⟩ := ih
    refine ⟨c • Θ, h.smul c, fun f => ?_⟩
    rw [map_smul, LinearMap.smul_apply, e, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext Y
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

end LocalField

theorem lieAlgebraSubgroupFourierRegularityReduction :
    LieAlgebraSubgroupFourierRegularityReductionStatement.{u, v} := by
  intro hHowe hDens hDom F _ _ _ _ _ A _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro Γ hΓ hfin hcomm ψ B hB μ ω hω T hT
  let : MeasurableSpace Aˣ := borel Aˣ
  have : BorelSpace Aˣ := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F A
  have := t2Space_of_finiteDimensional F A
  have := locallyCompactSpace_of_finiteDimensional F A
  have := secondCountableTopology_of_finiteDimensional F A
  have := compactOpenExhaustion_of_finiteDimensional F A
  have : NonarchimedeanAddGroup A :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, -, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  have : TotallyDisconnectedSpace A := inferInstance
  obtain ⟨ω₀, hω₀, D, hD, hinv, hωD, hDω₀⟩ := hDom F A ω hω
  let he := isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate
  have hlocal : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ ∃ θ : A → ℂ,
      (∀ _ : Unit, LocallyIntegrableOn θ U μ.measure ∧
        ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ U →
          distributionFourier ψ hB.isSymm hB.nondegenerate μ T f = ∫ y, f y * θ y ∂μ.measure) ∧
      ∀ y ∈ U ∩ (∅ : Set A), ∀ᶠ z in nhds y, θ z = θ y := by
    intro x
    obtain ⟨M, hMc, hMo, hxM⟩ :=
      CompactOpenExhaustion.exists_superset ({x} : Set A) isCompact_singleton
    have hL : IsOpen (he.annihilator (M : Set A) : Set A) := he.isOpen_annihilator hMc
    obtain ⟨R, hR, hTR⟩ := exists_mem_span_regularSubgroupOrbitals_eq F hHowe hDens Γ hΓ hfin hcomm
      hω₀ hD hinv hωD hDω₀ (he.annihilator (M : Set A)) hL T hT
    obtain ⟨θ, hθ, hRθ⟩ := exists_density_of_mem_span_regularSubgroupOrbitals F hHowe Γ hΓ hfin hcomm
      ψ B hB μ hR
    refine ⟨M, hMo, hxM rfl, θ, fun _ => ⟨hθ.locallyIntegrableOn _, fun f hf => ?_⟩, ?_⟩
    · have hinvf : ∀ t ∈ he.annihilator (M : Set A), ∀ X : A,
          pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f (X + t) =
            pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f X :=
        fun t ht X => bicharacterFourierSB_annihilatorInvariant μ.measure he M f hf t ht X
      rw [distributionFourier_apply, hTR _ hinvf, ← distributionFourier_apply, hRθ f]
      congr 1
      funext y
      exact mul_comm _ _
    · intro y hy
      exact absurd hy.2 (Set.notMem_empty y)
  obtain ⟨Θ, hΘ, -⟩ := Distribution.exists_locallyIntegrableDensity_of_locally.{v, 0} A
    (fun _ : Unit => μ.measure)
    (fun _ : Unit => distributionFourier ψ hB.isSymm hB.nondegenerate μ T) ∅ hlocal
  obtain ⟨hΘi, hΘe⟩ := hΘ ()
  refine ⟨Θ, hΘi, fun f => ?_⟩
  rw [hΘe f]
  congr 1
  funext y
  exact mul_comm _ _

end Langlands.HarmonicAnalysis
