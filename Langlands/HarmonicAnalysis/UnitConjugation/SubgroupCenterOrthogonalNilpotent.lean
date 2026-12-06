import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCenterOrthogonalVanishing
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCentralNilpotentDensityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupNilpotentInvariantSpan

/-! # Subgroup-invariant nilpotent distributions on the trace complement -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Module QuotientIntegration RegularOrbitalDensityReduction

universe u v

section Distributions

variable {F : Type u} [Field F] [TopologicalSpace F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A]

local notation "V" => centerOrthogonal F A
local notation "Zc" => centerSubmodule F A

private theorem comp_extendTest_mem_nilpotent_of_supported {Γ : Subgroup Aˣ} {T : Distribution A}
    (hT : IsSubgroupConjugationInvariant Γ T)
    (hSupp : T ∈ Distribution.supportedOn (closure {X : A | IsNilpotent X}))
    (α : SchwartzBruhat Zc) :
    T.comp (extendTest α) ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ := by
  refine ⟨comp_extendTest_mem_centerOrthogonalSubgroupInvariant hT α, ?_⟩
  intro β hβ
  apply hSupp
  intro X hX
  have hXV : X ∈ V := closure_nilpotent_subset_centerOrthogonal hX
  rw [show X = ((⟨X, hXV⟩ : V) : A) from rfl, extendTest_apply_coe, hβ _ hX, mul_zero]

/-- Invariant distributions supported on one central translate of the nilpotent cone
are obtained by translation and restriction to the trace complement. -/
theorem exists_centerOrthogonalSubgroupNilpotentInvariant_of_translate
    {Γ : Subgroup Aˣ} {α : SchwartzBruhat Zc} (hα : α 0 = 1) {Z : A}
    (hZ : Z ∈ Subalgebra.center F A) {S : Distribution A}
    (hS : S ∈ subgroupInvariantSupportedIn Γ {X : A | IsNilpotent (X - Z)}) :
    ∃ S₂ ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ, ∀ f : SchwartzBruhat A,
      S f = S₂ (restrictCenterOrthogonal (translateTest Z f)) := by
  obtain ⟨hSinv, hSsupp⟩ := (mem_subgroupInvariantSupportedIn_iff _ _ _).1 hS
  have hnegZ : -Z ∈ Subalgebra.center F A := Subalgebra.neg_mem _ hZ
  let S₁ : Distribution A := S.comp (translateTest (-Z)).toLinearMap
  have hS₁inv : IsSubgroupConjugationInvariant Γ S₁ := by
    rw [isSubgroupConjugationInvariant_iff]
    intro u hu g
    change S (translateTest (-Z) _) = S (translateTest (-Z) g)
    rw [translateTest_pullback_conjugation hnegZ]
    exact (isSubgroupConjugationInvariant_iff Γ S).1 hSinv u hu _
  have hS₁supp : S₁ ∈ Distribution.supportedOn (closure {X : A | IsNilpotent X}) := by
    intro g hg
    apply hSsupp
    intro Y hY
    have hsub : conjugationSaturation {X : A | IsNilpotent (X - Z)} ⊆
        (Homeomorph.addRight (-Z)) ⁻¹' {X : A | IsNilpotent X} := by
      intro W hW
      obtain ⟨u, X, hX, rfl⟩ := mem_conjugationSaturation_iff.1 hW
      have hZu : (u : A) * Z * ((u⁻¹ : Aˣ) : A) = Z := by
        rw [(Subalgebra.mem_center_iff (R := F)).1 hZ (u : A), mul_assoc, Units.mul_inv, mul_one]
      change IsNilpotent ((u : A) * X * ((u⁻¹ : Aˣ) : A) + -Z)
      rw [← sub_eq_add_neg, ← hZu, ← sub_mul, ← mul_sub]
      exact isNilpotent_of_mem_conjugationSaturation hX
        (mem_conjugationSaturation_iff.2 ⟨u, X - Z, rfl, rfl⟩)
    have hY' := closure_mono hsub hY
    rw [← Homeomorph.preimage_closure] at hY'
    exact hg _ hY'
  refine ⟨S₁.comp (extendTest α), comp_extendTest_mem_nilpotent_of_supported hS₁inv hS₁supp α, ?_⟩
  intro f
  have h1 : S f = S₁ (translateTest Z f) := by
    change S f = S (translateTest (-Z) (translateTest Z f))
    congr 1
    ext X
    rw [translateTest_apply, translateTest_apply, neg_add_cancel_right]
  rw [h1, apply_eq_comp_extendTest_restrict hS₁supp hα]

private theorem comp_restrict_mem_subgroupInvariantSupportedIn {Γ : Subgroup Aˣ}
    {S : Distribution V} (hS : S ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ) :
    S.comp restrictCenterOrthogonal ∈ subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X} := by
  refine ⟨isSubgroupConjugationInvariant_comp_restrict hS.1, ?_⟩
  intro f hf
  rw [conjugationSaturation_nilpotent] at hf
  exact hS.2 _ fun Y hY => hf Y hY

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- An invariant distribution on the trace complement annihilates an orbitally vanishing test
if all invariant distributions supported on the nilpotent cone annihilate the test. -/
theorem centerOrthogonalSubgroupInvariant_apply_eq_zero
    (hCentral : LieAlgebraSubgroupCentralNilpotentDensityStatement.{u, v})
    (hSmall : ∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
      finrank F B < finrank F A → SubgroupRegularOrbitalDensityFor F (A := B))
    {Γ : Subgroup Aˣ} (hΓ : IsOpen (Γ : Set Aˣ)) (hIndex : Γ.FiniteIndex) (hComm : commutator Aˣ ≤ Γ)
    {α : SchwartzBruhat Zc} (hα : α 0 = 1)
    {S : Distribution V} (hS : S ∈ centerOrthogonalSubgroupInvariant (F := F) Γ)
    {β : SchwartzBruhat V} (hβ : CenterOrthogonalSubgroupVanishing F Γ β)
    (hN : ∀ R ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ, R β = 0) : S β = 0 := by
  have key := hCentral F A hSmall Γ hΓ hIndex hComm (extendTest α β) (hβ α) ?_
    (S.comp restrictCenterOrthogonal) (isSubgroupConjugationInvariant_comp_restrict hS)
  · rwa [LinearMap.comp_apply, restrict_extendTest, hα, one_smul] at key
  · intro Z hZ S' hS'
    obtain ⟨S₂, hS₂, hS₂eq⟩ :=
      exists_centerOrthogonalSubgroupNilpotentInvariant_of_translate hα hZ hS'
    rw [hS₂eq, show translateTest Z (extendTest α β) =
      extendTest (translateTest (⟨Z, hZ⟩ : Zc) α) β from
        translateTest_extendTest α β ⟨Z, hZ⟩, restrict_extendTest, map_smul, hN S₂ hS₂,
      smul_zero]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Transport of a nilpotent subgroup orbital distribution to the trace complement. -/
theorem comp_extendTest_mem_centerOrthogonalSubgroupNilpotentInvariant
    {Γ : Subgroup Aˣ} [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ))
    {R : Distribution A} (hR : R ∈ subgroupNilpotentOrbitals Γ) (α : SchwartzBruhat Zc) :
    R.comp (extendTest α) ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ := by
  obtain ⟨N, hN, _, _, μG, _, μH, _, _, ν, hcompat, hconv, rfl⟩ := hR
  have hSupp : subgroupOrbitalDistribution N Γ ν hconv ∈
      subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X} :=
    subgroupInvariantSupportedIn_mono (ω := {N}) (ω' := {X : A | IsNilpotent X})
      le_rfl (Set.singleton_subset_iff.mpr hN)
      (subgroupOrbitalDistribution_mem_subgroupInvariantSupportedIn_of_isCompatible
        N Γ hΓ μG μH ν hcompat hconv)
  refine comp_extendTest_mem_nilpotent_of_supported hSupp.1 ?_ α
  have hs := (mem_subgroupInvariantSupportedIn_iff _ _ _).1 hSupp
  rw [conjugationSaturation_nilpotent] at hs
  exact hs.2

end Distributions

/-- Under convergence of nilpotent orbital measures, subgroup-invariant nilpotent
distributions on the trace complement are finite dimensional and spanned by the
restrictions of nilpotent orbital distributions via product extension. -/
def SubgroupCenterOrthogonalNilpotentSpanStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    HasConvergentNilpotentOrbitalMeasures A →
      ∀ (Γ : Subgroup Aˣ) [Γ.Normal] [Γ.FiniteIndex], IsOpen (Γ : Set Aˣ) →
        ∀ α : SchwartzBruhat (centerSubmodule F A), α 0 = 1 →
          FiniteDimensional ℂ (centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ) ∧
            centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ =
              Submodule.span ℂ ((fun T : Distribution A => T.comp (extendTest α)) ''
                subgroupNilpotentOrbitals Γ)

theorem subgroupCenterOrthogonalNilpotentSpan :
    SubgroupCenterOrthogonalNilpotentSpanStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ hConv Γ _ _ hΓ α hα
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : T2Space A := t2Space_of_finiteDimensional F A
  let N := subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X}
  let M := centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ
  let p : Distribution A →ₗ[ℂ] Distribution (centerOrthogonal F A) := (extendTest α).dualMap
  obtain ⟨hFin, hSpan⟩ := subgroupNilpotentInvariantSpan_of_convergentOrbitalMeasures F Γ hΓ hConv
  let : FiniteDimensional ℂ N := hFin
  have hRetract (S : Distribution (centerOrthogonal F A)) : p (S.comp restrictCenterOrthogonal) = S := by
    ext β
    change S (restrictCenterOrthogonal (extendTest α β)) = S β
    rw [restrict_extendTest, hα, one_smul]
  have hMap : M ≤ N.map p := by
    intro S hS
    exact ⟨S.comp restrictCenterOrthogonal, comp_restrict_mem_subgroupInvariantSupportedIn hS,
      hRetract S⟩
  refine ⟨Submodule.finiteDimensional_of_le hMap, le_antisymm ?_ ?_⟩
  · intro S hS
    rw [← hRetract S]
    exact Submodule.apply_mem_span_image_of_mem_span p
      (hSpan (comp_restrict_mem_subgroupInvariantSupportedIn hS))
  · apply Submodule.span_le.mpr
    rintro _ ⟨R, hR, rfl⟩
    exact comp_extendTest_mem_centerOrthogonalSubgroupNilpotentInvariant hΓ hR α

end Langlands.HarmonicAnalysis.UnitConjugation
