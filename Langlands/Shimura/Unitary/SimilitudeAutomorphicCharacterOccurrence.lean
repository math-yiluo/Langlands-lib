import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter
import Langlands.Representation.Archimedean.HarishChandraCentralCharacter
import Langlands.Representation.Archimedean.RelativeCohomologyCharacter
import Langlands.Representation.Archimedean.GKModuleOrthogonal
import Langlands.Cohomology.DivisibleSystem.ScalarExtension
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # The specified Hecke occurrence in a central character of automorphic forms -/

noncomputable section

open scoped TensorProduct
open NumberField Algebra Langlands.Cohomology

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

private abbrev fixedLevelHasInvariantComplements {G K L M : Type*} [Group G] [Group K]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
    {σG : Representation ℂ G M} (U : Subgroup G)
    (σK : Representation ℂ K M) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hK : ∀ g k, σG g * σK k = σK k * σG g)
    (hL : ∀ g x, σG g * σL x = σL x * σG g) : Prop :=
  GKModuleOrthogonal.HasInvariantComplements
    (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)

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
  {K : Type} [Field K] [Algebra ℚ K] {V W : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 1200000

/-- The level Hecke multiplicity in automorphic relative cohomology for one central character. -/
abbrev automorphicCharacterHeckeMultiplicity [Algebra K ℂ] (χ : Z →* ℂˣ) (i : ℕ) :=
  letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had U ρ i
  fixedVectors (baseChangeRepresentation ℂ πf) U →ₗ[LevelHeckeAlgebra ℂ U]
    D.automorphicCharacterLevelCohomology C z χ hz had U ρ i

/-- Simultaneous invariant complements for the archimedean actions at one level and character. -/
abbrev automorphicCharacterLevelHasInvariantComplements (χ : Z →* ℂˣ) : Prop :=
  fixedLevelHasInvariantComplements (M := D.automorphicCharacterForms C z χ)
    (L := D.complexLieAlgebra) (σG := D.automorphicCharacterFiniteAction C z χ) U
    (D.automorphicCharacterKAction C z χ hz) (D.automorphicCharacterLieAction C z χ had)
    (D.automorphicCharacterFiniteAction_commute_k C z χ hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ had)

/-- If the fixed-level character spaces have invariant complements, the cohomological
embedding contributes a nonzero Hecke map to the matching relative cohomology. -/
theorem exists_nontrivial_automorphicCharacterHeckeMultiplicity_of_invariantComplements (j : K →+* ℂ)
    (i : ℕ) (hfix : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U, πf g v = v)
    (hcoh : D.IsCohomologicalAutomorphicFinitePart C j πf ρ i)
    (hcomp : ∀ χ : Z →* ℂˣ, D.automorphicCharacterLevelHasInvariantComplements C z hz had U χ) :
    letI : Algebra K ℂ := j.toAlgebra
    ∃ χ : Z →* ℂˣ, Nontrivial (D.automorphicCharacterHeckeMultiplicity C z hz had U πf ρ χ i) := by
  let : Algebra K ℂ := j.toAlgebra
  obtain ⟨X, _, _, ρX, πX, hX, hi, ⟨Ψ, hΨ, hΨK, hΨL, hΨG⟩, hH⟩ := hcoh
  let P := D.archimedeanPair C
  let χ := P.centralCharacter hX hi z hz had
  let Aχ := D.automorphicCharacterForms C z χ
  let ρA := D.automorphicCharacterKAction C z χ hz
  let πA := D.automorphicCharacterLieAction C z χ had
  let σA := D.automorphicCharacterFiniteAction C z χ
  have hΨχ (t : X ⊗[ℂ] (ℂ ⊗[K] V)) : Ψ t ∈ Aχ := by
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
  let σf := baseChangeRepresentation ℂ πf
  have hG (g : D.rationalInvolution.FiniteAdelicPoints) (x : X) (v : ℂ ⊗[K] V) :
      Ψχ (x ⊗ₜ[ℂ] σf g v) = σA g (Ψχ (x ⊗ₜ[ℂ] v)) :=
    Subtype.ext (LinearMap.congr_fun (hΨG g) (x ⊗ₜ[ℂ] v))
  have hK (k : D.archimedeanCentralizer C) (x : X) (v : ℂ ⊗[K] V) :
      Ψχ (ρX k x ⊗ₜ[ℂ] v) = ρA k (Ψχ (x ⊗ₜ[ℂ] v)) :=
    Subtype.ext (LinearMap.congr_fun (hΨK k) (x ⊗ₜ[ℂ] v))
  have hL (y : D.complexLieAlgebra) (x : X) (v : ℂ ⊗[K] V) :
      Ψχ (πX y x ⊗ₜ[ℂ] v) = πA y (Ψχ (x ⊗ₜ[ℂ] v)) :=
    Subtype.ext (LinearMap.congr_fun (hΨL y) (x ⊗ₜ[ℂ] v))
  obtain ⟨v, hv, hvU⟩ := hfix
  let u : fixedVectors (R := ℂ) (V := ℂ ⊗[K] V) σf U := ⟨1 ⊗ₜ v, fun g => by
    change σf (g : D.rationalInvolution.FiniteAdelicPoints) (1 ⊗ₜ v) = 1 ⊗ₜ v
    rw [baseChangeRepresentation_apply_tmul, hvU g g.2]⟩
  have hu : u ≠ 0 := fun h => hv ((Module.FaithfullyFlat.one_tmul_eq_zero_iff K V (A := ℂ) v).mp
    (congrArg Subtype.val h))
  let hAK := D.automorphicCharacterFiniteAction_commute_k C z χ hz
  let hAL := D.automorphicCharacterFiniteAction_commute_lie C z χ had
  let eval := fixedLevelTensorEvaluation (W := Aχ) (σG := σA) (ρG := σf)
    (L := D.complexLieAlgebra) U ρA πA
    hAK hAL Ψχ hG hK hL
  have heval_inj := fixedLevelTensorEvaluation_injective (W := Aχ) (σG := σA) (ρG := σf)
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
  exact nontrivial_fixedLevelTensorCohomologyHom_of_split_eval (W := Aχ) (σG := σA) (ρG := σf)
    (L := D.complexLieAlgebra) U ρA πA hAK hAL
    Ψχ hG hK hL P (D.coefficientCharacterKAction C z (χ⁻¹) hz ρ)
    (D.coefficientCharacterLieAction C z (χ⁻¹) had ρ) i u b hb

end Langlands.Shimura.CentralSimpleUnitaryData
