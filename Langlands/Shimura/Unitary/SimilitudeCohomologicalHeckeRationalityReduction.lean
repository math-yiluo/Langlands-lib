import Langlands.Shimura.Unitary.SimilitudeCohomologicalHeckeRationalityStatement
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterOccurrence
import Langlands.Shimura.LevelHeckeIrreducible

/-! # Fixed-level reduction of rational Hecke structures

A cohomological automorphic embedding with a complex finite factor gives a Hecke
occurrence in character relative cohomology at a level with invariant complements.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Archimedean
open HarishChandraPair LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_coefficientRetraction {K L X Y : Type*} [Group K] [LieRing L]
    [LieAlgebra ℂ L] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρX : Representation ℂ K X} {πX : L →ₗ⁅ℂ⁆ Module.End ℂ X}
    {ρY : Representation ℂ K Y} {πY : L →ₗ⁅ℂ⁆ Module.End ℂ Y}
    (hcompl : GKModuleOrthogonal.HasInvariantComplements ρY πY)
    (f : coefficientIntertwiners ρX πX ρY πY) (hf : Function.Injective f.1) :
    ∃ b : coefficientIntertwiners ρY πY ρX πX, b.1.comp f.1 = LinearMap.id := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  let S := LinearMap.range f.1
  have hSK (k : K) : ∀ v ∈ S, ρY k v ∈ S := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ρX k x, hK k x⟩
  have hSL (x : L) : ∀ v ∈ S, πY x v ∈ S := by
    rintro _ ⟨v, rfl⟩
    exact ⟨πX x v, hL x v⟩
  obtain ⟨S', hS'K, hS'L, hSS'⟩ := hcompl S hSK hSL
  let b := (LinearEquiv.ofInjective f.1 hf).symm.toLinearMap.comp (S.projectionOnto S' hSS')
  have hb (v : Y) : f.1 (b v) = S.projection S' hSS' v :=
    LinearEquiv.ofInjective_symm_apply f.1 (h := hf) (S.projectionOnto S' hSS' v)
  have hb' : b ∈ coefficientIntertwiners ρY πY ρX πX := by
    apply mem_coefficientIntertwiners.mpr
    constructor
    · intro k v
      apply hf
      rw [hb, hK, hb]
      exact ComplexTemperedComplement.projection_comm hSS' _ (hSK k) (hS'K k) v
    · intro x v
      apply hf
      rw [hb, hL, hb]
      exact ComplexTemperedComplement.projection_comm hSS' _ (hSL x) (hS'L x) v
  refine ⟨⟨b, hb'⟩, ?_⟩
  apply LinearMap.ext
  intro v
  apply hf
  change f.1 (b (f.1 v)) = f.1 v
  rw [hb, Submodule.projection_apply_of_mem_left hSS' (LinearMap.mem_range_self f.1 v)]

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {Z : Type*} [Group Z] (z : Z →* D.archimedeanCentralizer C)
  (hz : ∀ a k, Commute (z a) k) (had : ∀ a x, (D.archimedeanPair C).ad (z a) x = x)
  (U : Subgroup D.rationalInvolution.FiniteAdelicPoints)
  {K : Type} [Field K] [Algebra ℚ K] {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 1200000

section Occurrence

variable [Algebra K ℂ] {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  (ρX : Representation ℂ (D.archimedeanCentralizer C) X)
  (πX : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X)
  (πf : Representation ℂ D.rationalInvolution.FiniteAdelicPoints V)

/-- A nonzero fixed vector and invariant complements give a nonzero Hecke map from the
complex finite factor into the relative cohomology for some central character. -/
theorem exists_nontrivial_complexAutomorphicCharacterHeckeHom_of_invariantComplements (i : ℕ)
    (hX : (D.archimedeanPair C).IsGKModule ρX πX) (hi : IsIrreducibleGKModule ρX πX)
    (Ψ : X ⊗[ℂ] V →ₗ[ℂ] D.automorphicForms C) (hΨ : Function.Injective Ψ)
    (hΨK : ∀ k, Ψ ∘ₗ (ρX k).rTensor V = D.automorphicKAction C k ∘ₗ Ψ)
    (hΨL : ∀ x, Ψ ∘ₗ (πX x).rTensor V = D.automorphicLie C x ∘ₗ Ψ)
    (hΨG : ∀ g, Ψ ∘ₗ (πf g).lTensor X = D.automorphicFiniteAction C g ∘ₗ Ψ)
    (hH : Nontrivial ((D.archimedeanPair C).tensorCohomology ρX πX
      (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i))
    (u : fixedVectors πf U) (hu : u ≠ 0)
    (hcomp : ∀ χ : Z →* ℂˣ, D.automorphicCharacterLevelHasInvariantComplements C z hz had U χ) :
    ∃ χ : Z →* ℂˣ,
      letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had U ρ i
      Nontrivial (fixedVectors πf U →ₗ[LevelHeckeAlgebra ℂ U]
        D.automorphicCharacterLevelCohomology C z χ hz had U ρ i) := by
  let P := D.archimedeanPair C
  let χ := P.centralCharacter hX hi z hz had
  let Aχ := D.automorphicCharacterForms C z χ
  let ρA := D.automorphicCharacterKAction C z χ hz
  let πA := D.automorphicCharacterLieAction C z χ had
  let σA := D.automorphicCharacterFiniteAction C z χ
  have hΨχ (t : X ⊗[ℂ] V) : Ψ t ∈ Aχ := by
    intro a
    change D.automorphicKAction C (z a) (Ψ t) = (χ a : ℂ) • Ψ t
    change ((D.automorphicKAction C (z a)).comp Ψ) t = ((χ a : ℂ) • Ψ) t
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro x v
    have he := LinearMap.congr_fun (hΨK (z a)) (x ⊗ₜ[ℂ] v)
    change Ψ (ρX (z a) x ⊗ₜ[ℂ] v) = D.automorphicKAction C (z a) (Ψ (x ⊗ₜ[ℂ] v)) at he
    rw [P.centralCharacter_smul hX hi z hz had a x, ← TensorProduct.smul_tmul', map_smul] at he
    exact he.symm
  let Ψχ := Ψ.codRestrict Aχ hΨχ
  have hΨχinj : Function.Injective Ψχ := fun _ _ h => hΨ (congrArg Subtype.val h)
  have hG (g : D.rationalInvolution.FiniteAdelicPoints) (x : X) (v : V) :
      Ψχ (x ⊗ₜ[ℂ] πf g v) = σA g (Ψχ (x ⊗ₜ[ℂ] v)) :=
    Subtype.ext (LinearMap.congr_fun (hΨG g) (x ⊗ₜ[ℂ] v))
  have hK (k : D.archimedeanCentralizer C) (x : X) (v : V) :
      Ψχ (ρX k x ⊗ₜ[ℂ] v) = ρA k (Ψχ (x ⊗ₜ[ℂ] v)) :=
    Subtype.ext (LinearMap.congr_fun (hΨK k) (x ⊗ₜ[ℂ] v))
  have hL (y : D.complexLieAlgebra) (x : X) (v : V) :
      Ψχ (πX y x ⊗ₜ[ℂ] v) = πA y (Ψχ (x ⊗ₜ[ℂ] v)) :=
    Subtype.ext (LinearMap.congr_fun (hΨL y) (x ⊗ₜ[ℂ] v))
  let hAK := D.automorphicCharacterFiniteAction_commute_k C z χ hz
  let hAL := D.automorphicCharacterFiniteAction_commute_lie C z χ had
  let eval := fixedLevelTensorEvaluation (W := Aχ) (σG := σA) (ρG := πf)
    (L := D.complexLieAlgebra) U ρA πA
    hAK hAL Ψχ hG hK hL
  have heval_inj := fixedLevelTensorEvaluation_injective (W := Aχ) (σG := σA) (ρG := πf)
    (L := D.complexLieAlgebra) U ρA πA hAK hAL Ψχ hG hK hL hΨχinj hu
  let : AddCommGroup Aχ := Aχ.addCommGroup
  let : Module ℂ Aχ := Aχ.module
  let S : Submodule ℂ Aχ := fixedVectors (R := ℂ) (V := Aχ) σA U
  let : AddCommGroup S := Submodule.addCommGroup S
  let : Module ℂ S := Submodule.module S
  obtain ⟨b, hb⟩ := exists_coefficientRetraction (Y := S) (hcomp χ) (eval u) heval_inj
  let ρW := D.coefficientKRepresentation C ρ
  let πW := D.coefficientLie ρ
  have hWK (a : Z) (k : D.archimedeanCentralizer C) :
      ρW (z a) * ρW k = ρW k * ρW (z a) := by
    rw [← map_mul, ← map_mul, (hz a k).eq]
  have hχX (a : Z) (x : X) : ρX (z a) x = (↑(((χ⁻¹) a)⁻¹) : ℂ) • x := by
    have h := P.centralCharacter_smul hX hi z hz had a x
    simpa only [MonoidHom.inv_apply, inv_inv] using h
  have hweight := P.tensorCohomologyCharacterMap_surjective ρW πW z (χ⁻¹) hWK
    (D.coefficientCentralKAction_commute_lie C z had ρ) (π := πX) had hχX i
  let := hH
  let := hweight.nontrivial
  refine ⟨χ, ?_⟩
  exact nontrivial_fixedLevelTensorCohomologyHom_of_split_eval (W := Aχ) (σG := σA) (ρG := πf)
    (L := D.complexLieAlgebra) U ρA πA hAK hAL
    Ψχ hG hK hL P (D.coefficientCharacterKAction C z (χ⁻¹) hz ρ)
    (D.coefficientCharacterLieAction C z (χ⁻¹) had ρ) i u b hb

end Occurrence

section ScalarExtension

private theorem cohomologyModule_isScalarTower {H L Y T : Type*}
    [Group H] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup Y] [Module ℂ Y]
    [Ring T] [Algebra ℂ T] [Module T Y] [IsScalarTower ℂ T Y]
    (P : HarishChandraPair H L) {ρY : Representation ℂ H Y}
    {πY : L →ₗ⁅ℂ⁆ Module.End ℂ Y}
    (h : ∀ t : T, Algebra.lsmul ℂ ℂ Y t ∈ coefficientIntertwiners ρY πY ρY πY) (i : ℕ) :
    letI := P.cohomologyModule h i
    IsScalarTower ℂ T (P.cohomology ρY πY i) := by
  let := P.cohomologyModule h i
  refine IsScalarTower.of_algebraMap_smul fun r v => ?_
  change P.cohomologyAlgebraAction h i (algebraMap ℂ T r) v = r • v
  rw [AlgHom.commutes]
  rfl

variable [Algebra K ℂ] (χ : Z →* ℂˣ)

private theorem automorphicCharacterLevel_isScalarTower (i : ℕ) :
    letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had U ρ i
    IsScalarTower ℂ (LevelHeckeAlgebra ℂ U)
      (D.automorphicCharacterLevelCohomology C z χ hz had U ρ i) := by
  let Aχ := D.automorphicCharacterForms C z χ
  let : AddCommGroup Aχ := Aχ.addCommGroup
  let : Module ℂ Aχ := Aχ.module
  let S : Submodule ℂ Aχ := fixedVectors (D.automorphicCharacterFiniteAction C z χ) U
  let : AddCommGroup S := S.addCommGroup
  let : Module ℂ S := S.module
  let Wχ := D.coefficientCharacterVectors C z (χ⁻¹) ρ
  let : AddCommGroup Wχ := Wχ.addCommGroup
  let : Module ℂ Wχ := Wχ.module
  unfold automorphicCharacterLevelCohomologyModule fixedLevelTensorCohomologyModule
  exact cohomologyModule_isScalarTower (Y := S ⊗[ℂ] Wχ) _ _ i

end ScalarExtension

section Level

variable [Algebra K ℂ] {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  (ρX : Representation ℂ (D.archimedeanCentralizer C) X)
  (πX : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X)
  (πf : Representation ℂ D.rationalInvolution.FiniteAdelicPoints V)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option quotPrecheck false in
local notation "Rel(" J "," χ "," i ")" =>
  D.automorphicCharacterLevelCohomology C z χ hz had (J).subgroup ρ i

/-- Invariant complements and a double-coset-compatible comparison with finite-dimensional
coefficient-field spaces give the rational Hecke structure at a compact open level. -/
def SimilitudeCohomologicalHeckeRationalityReductionStatement : Prop :=
  (D.archimedeanPair C).IsGKModule ρX πX → IsIrreducibleGKModule ρX πX →
  πf.IsIrreducible → Langlands.IsSmooth πf →
  ∀ Ψ : X ⊗[ℂ] V →ₗ[ℂ] D.automorphicForms C, Function.Injective Ψ →
  (∀ k, Ψ ∘ₗ (ρX k).rTensor V = D.automorphicKAction C k ∘ₗ Ψ) →
  (∀ x, Ψ ∘ₗ (πX x).rTensor V = D.automorphicLie C x ∘ₗ Ψ) →
  (∀ g, Ψ ∘ₗ (πf g).lTensor X = D.automorphicFiniteAction C g ∘ₗ Ψ) →
  ∀ i : ℕ, Nontrivial ((D.archimedeanPair C).tensorCohomology ρX πX
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i) →
  haveI : Module.Finite ℚ A := D.finite_rat
  ∀ J : CompactOpenLevel Gf,
    (∀ χ : Z →* ℂˣ, D.automorphicCharacterLevelHasInvariantComplements C z hz had J.subgroup χ) →
    (∀ χ : Z →* ℂˣ,
      letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had J.subgroup ρ i
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (_ : Module.Finite K M)
        (T : Gf → Module.End K M) (f : Rel(J, χ, i) →ₗ[ℂ] ℂ ⊗[K] M),
        Function.Injective f ∧ ∀ g v,
          f ((doubleCoset J g : LevelHeckeAlgebra ℂ J.subgroup) • v) =
            (T g).baseChange ℂ (f v)) →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (_ : Module.Finite K M)
      (T : Gf → Module.End K M) (ι : fixedVectors πf J.subgroup →ₗ[ℂ] ℂ ⊗[K] M),
      Function.Injective ι ∧ ∀ g v, ι (heckeOperator πf J J g v) = (T g).baseChange ℂ (ι v)

/-- The Hecke occurrence followed by the comparison gives the fixed-level rational embedding. -/
theorem exists_rationalHeckeEmbedding_of_automorphicLevelComparison :
    D.SimilitudeCohomologicalHeckeRationalityReductionStatement C z hz had ρ ρX πX πf := by
  intro hX hi hirr hsmooth Ψ hΨ hΨK hΨL hΨG i hH
  let : Module.Finite ℚ A := D.finite_rat
  intro J hcomp hcompare
  by_cases hfix : fixedVectors πf J.subgroup = ⊥
  · refine ⟨(⊥ : Submodule K K), inferInstance, inferInstance, inferInstance, 0, 0, ?_, ?_⟩
    · intro x y _
      exact Subtype.ext (((Submodule.eq_bot_iff _).mp hfix _ x.property).trans
        (((Submodule.eq_bot_iff _).mp hfix _ y.property).symm))
    · intro g v
      simp
  let : Nontrivial (fixedVectors πf J.subgroup) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  obtain ⟨u, hu⟩ := exists_ne (0 : fixedVectors πf J.subgroup)
  obtain ⟨χ, hχ⟩ := D.exists_nontrivial_complexAutomorphicCharacterHeckeHom_of_invariantComplements
    C z hz had J.subgroup ρ ρX πX πf i hX hi Ψ hΨ hΨK hΨL hΨG hH u hu hcomp
  let := D.automorphicCharacterLevelCohomologyModule C z χ hz had J.subgroup ρ i
  let := D.automorphicCharacterLevel_isScalarTower C z hz had J.subgroup ρ χ i
  let := hχ
  obtain ⟨m, hm⟩ := exists_ne
    (0 : fixedVectors πf J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup] Rel(J, χ, i))
  let := isSimpleModule_fixedVectors J πf hsmooth hirr hfix
  have hm_inj : Function.Injective m := LinearMap.injective_of_ne_zero hm
  obtain ⟨M, _, _, _, T, f, hf, hT⟩ := hcompare χ
  refine ⟨M, inferInstance, inferInstance, inferInstance, T, f.comp (m.restrictScalars ℂ),
    hf.comp hm_inj, ?_⟩
  intro g v
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← doubleCoset_smul πf J g,
    map_smul] using hT g (m v)

end Level

end Langlands.Shimura.CentralSimpleUnitaryData
