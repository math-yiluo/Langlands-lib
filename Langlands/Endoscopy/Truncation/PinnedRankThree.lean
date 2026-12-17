import Langlands.Endoscopy.Truncation.PinnedHeight
import Langlands.Endoscopy.Truncation.Equivariance
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.ArthurTruncationLocalBoundedness

/-! # The two maximal parabolic cutoffs for GL₃ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
open Global Global.AdelicGroupPoints Global.ArthurTruncation
open Aubert.General.RationalPointFamily.GL
open MeasureTheory Global.ArthurTruncation.Idempotence

universe u

open AdelicSubgroupPoints in
/-- The quotient measure in Arthur truncation gives constant functions their
original value as constant term. -/
theorem constantTerm_const {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (c : ℂ) (x : AdelicGroupPoints F G) :
    HasConstantTerm F i ν J (fun _ => c) x ∧ constantTerm F i ν J (fun _ => c) x = c := by
  let U := SubgroupFunctor.range (Standard.unipotentHom i ν J)
  have : IsClosed (adelicPoints F G U : Set (AdelicGroupPoints F G)) :=
    isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
  let : CompactSpace (RationalQuotient F G U) := by
    unfold U
    rw [(Standard.isRepresentedBy_unipotentHom i ν J).2]
    exact StandardConstantTerm.compactSpace_standardUnipotent F G i ν hG hi hν J hJ
  let m := normalizedRationalQuotientHaarMeasure F G U
  let : IsProbabilityMeasure m := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  change Integrable (fun _ => c) m ∧ (∫ _, c ∂m) = c
  exact ⟨integrable_const c, by simp⟩

variable (F : Type u) [Field F] (n : ℕ)

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => diagonalTorus (Fin n) (CommRingCat.of F)
local notation "htor" => isMaximalSplitTorus_diagonalTorus (n := Fin n) F

variable [NumberField F]

local notation "H₀" => ArthurTruncation.height htor (isIwasawaCompact_upper F n)
  (bijective_restrictToTorus_upper F n)

/-- Prescribe the upper Iwasawa height by a positive diagonal adelic point. -/
theorem exists_positive_diagonal_height (v : V 𝔻) :
    ∃ a ∈ PositiveRealTorus.intrinsicSubgroup F 𝔻,
      H₀ (AdelicGroupPoints.map F _ _ iD a) = v := by
  obtain ⟨a, ha, he⟩ := PositiveRealTorus.exists_characterLog_eq (htor).isSplitSubtorus.1
    (PositiveRealTorus.cocharacterFunctional v)
  refine ⟨a, ha, parameter_ext F n ?_⟩
  intro χ
  rw [eval_height_torus, he, realParameterPairing_tmul, one_mul,
    PositiveRealTorus.cocharacterFunctional_apply, eval_eq_pair]

private local instance glThreeFiniteType :
    LocallyOfFiniteType (groupScheme (Fin 3) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin 3))
  inferInstance

section Three

local notation "i₃" => diagonalTorus (Fin 3) (CommRingCat.of F)
local notation "ν₃" => upperCocharacter F 3
local notation "𝔻₃" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin 3))
local notation "Δ₃" => simpleRelativeRoots i₃ ν₃
local notation "α₀" => simpleRootCharacter F (N := 3) 0
local notation "α₁" => simpleRootCharacter F (N := 3) 1
local notation "h₃" => isMaximalSplitTorus_diagonalTorus (n := Fin 3) F
local notation "g₃" => isConnectedReductive_generalLinear F (Fin 3)

omit [NumberField F] in
private theorem three_simple : Δ₃ = {α₀, α₁} := by
  rw [GeneralLinearStandardFamily.simpleRelativeRoots_eq]
  ext χ
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro (rfl | h)
    · exact ⟨0, rfl⟩
    · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩

omit [NumberField F] in
private theorem three_ne : α₀ ≠ α₁ :=
  fun h => (by decide : (0 : Fin (3 - 1)) ≠ 1) (simpleRootCharacter_injective F h)

variable (D : RelativeRootReflectionData (diagonalTorus (Fin 3) (CommRingCat.of F)))

local notation "ω₃" => weight g₃ h₃ ν₃ D Δ₃
local notation "cut₃" => fun J => tauHat g₃ h₃ ν₃ D J Δ₃

omit [NumberField F] in
private theorem exists_three_weights (s t : ℝ) :
    ∃ v : V 𝔻₃, ω₃ α₀ v = s ∧ ω₃ α₁ v = t := by
  have ha : α₀ ∈ Δ₃ := by rw [three_simple]; simp
  have hb : α₁ ∈ Δ₃ := by rw [three_simple]; simp
  let a : relativeRoots i₃ := ⟨α₀, simpleRelativeRoots_subset_relativeRoots i₃ ν₃ ha⟩
  let b : relativeRoots i₃ := ⟨α₁, simpleRelativeRoots_subset_relativeRoots i₃ ν₃ hb⟩
  have hu := upperCocharacter_generic F 3
  refine ⟨s • D.realCoroot a + t • D.realCoroot b, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, weight_coroot g₃ h₃ D hu (Set.Subset.refl _) ha a ha,
      weight_coroot g₃ h₃ D hu (Set.Subset.refl _) ha b hb]
    simp [a, b, three_ne F]
  · rw [map_add, map_smul, map_smul, weight_coroot g₃ h₃ D hu (Set.Subset.refl _) hb a ha,
      weight_coroot g₃ h₃ D hu (Set.Subset.refl _) hb b hb]
    simp [a, b, (three_ne F).symm]

omit [NumberField F] in
private theorem three_cutoffs (v : V 𝔻₃) :
    cut₃ {α₀} v = (if 0 < ω₃ α₁ v then 1 else 0) ∧
    cut₃ {α₁} v = (if 0 < ω₃ α₀ v then 1 else 0) := by
  have hA : Δ₃ \ {α₀} = {α₁} := by
    rw [three_simple, Set.insert_sdiff_of_mem _ (Set.mem_singleton _)]
    exact Set.sdiff_singleton_eq_self (by simpa using three_ne F)
  have hB : Δ₃ \ {α₁} = {α₀} := by
    rw [three_simple, Set.pair_comm, Set.insert_sdiff_of_mem _ (Set.mem_singleton _)]
    exact Set.sdiff_singleton_eq_self (by simpa using (three_ne F).symm)
  simp only [tauHat_eq g₃ h₃ D _ (Set.Subset.refl Δ₃), hA, hB, Set.forall_mem_singleton,
    and_self]

local notation "H₃" => ArthurTruncation.height h₃ (isIwasawaCompact_upper F 3)
  (bijective_restrictToTorus_upper F 3)
local notation "G₃" => groupScheme (Fin 3) (CommRingCat.of F)
local notation "κ₃" => cutoffKernel g₃ h₃ D (isIwasawaCompact_upper F 3)
  (bijective_restrictToTorus_upper F 3)

private theorem kernel_one {J : Set (characterLattice 𝔻₃)} (hJ : J ⊆ Δ₃)
    (T : V 𝔻₃) (x : AdelicGroupPoints F G₃) :
    κ₃ J T (fun _ => 1) x = (cut₃ J (H₃ x - T) : ℂ) := by
  rw [cutoffKernel, (constantTerm_const g₃ h₃ (upperCocharacter_generic F 3) hJ 1 x).2, one_mul]

/-- The two maximal parabolics are exchanged. With the parameter transported
the cutoff stays one, while leaving it unchanged gives zero. -/
theorem pinned_three_cutoffs (hc : PinnedConeStatement.{u}) (hh : PinnedHeightStatement.{u})
    (e : G₃ ≅ G₃) (he : IsPinned e) (r : ℝ) :
    ∃ (x : AdelicGroupPoints F G₃) (T : V 𝔻₃),
      ω₃ α₀ T = r + 2 ∧ ω₃ α₁ T = r ∧
      ω₃ α₀ (H₃ x) = r + 1 ∧ ω₃ α₁ (H₃ x) = r + 1 ∧
      reverseParameter F 3 T ≠ T ∧
      κ₃ {α₀} T (fun _ => 1) x = 1 ∧
      κ₃ {α₁} (reverseParameter F 3 T) (fun _ => 1) (adelicPointsIso F e x) = 1 ∧
      κ₃ {α₁} T (fun _ => 1) (adelicPointsIso F e x) = 0 := by
  obtain ⟨T, hTa, hTb⟩ := exists_three_weights F D (r + 2) r
  obtain ⟨v, hva, hvb⟩ := exists_three_weights F D (r + 1) (r + 1)
  obtain ⟨a, _, ha⟩ := exists_positive_diagonal_height F 3 v
  let x := AdelicGroupPoints.map F _ _ i₃ a
  change H₃ x = v at ha
  have hx : H₃ (adelicPointsIso F e x) = reverseParameter F 3 v :=
    (height_pinned_standard F 3 hh e he x).trans (congrArg _ ha)
  have hb : α₁ ∈ Δ₃ := by rw [three_simple]; simp
  have hω (z : V 𝔻₃) : ω₃ α₀ (reverseParameter F 3 z) = ω₃ α₁ z := by
    have h := weight_reverseParameter F 3 hc D hb z
    rw [reverseCharacter_simpleRootCharacter] at h
    exact h
  have hA : {α₀} ⊆ Δ₃ := by rw [three_simple]; simp
  have hB := Set.singleton_subset_iff.mpr hb
  refine ⟨x, T, hTa, hTb, ha ▸ hva, ha ▸ hvb, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := hω T
    rw [h, hTa, hTb] at h'
    linarith
  · rw [kernel_one F D hA, (three_cutoffs F D _).1, map_sub, ha, hvb, hTb,
      ite_eq_left (by linarith), Int.cast_one]
  · rw [kernel_one F D hB, (three_cutoffs F D _).2, map_sub, hx, hω, hω, hvb, hTb,
      ite_eq_left (by linarith), Int.cast_one]
  · rw [kernel_one F D hB, (three_cutoffs F D _).2, map_sub, hx, hω, hvb, hTa,
      ite_eq_right (by linarith), Int.cast_zero]

end Three

/-- A nonfixed parameter and actual GL₃ point exhibiting the transported
maximal-parabolic summand and the full convergent comparison on constants. -/
def PinnedRankThreeStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F],
    ∃ e : groupScheme (Fin 3) (CommRingCat.of F) ≅ groupScheme (Fin 3) (CommRingCat.of F),
    IsPinned e ∧
    ∀ (D : RelativeRootReflectionData (diagonalTorus (Fin 3) (CommRingCat.of F))) (r : ℝ),
    let i := diagonalTorus (Fin 3) (CommRingCat.of F)
    let ν := upperCocharacter F 3
    let hG := isConnectedReductive_generalLinear F (Fin 3)
    let hi := isMaximalSplitTorus_diagonalTorus (n := Fin 3) F
    let hK := isIwasawaCompact_upper F 3
    let hρ := bijective_restrictToTorus_upper F 3
    let H := height hi hK hρ
    let ω := weight hG hi ν D (simpleRelativeRoots i ν)
    let a := simpleRootCharacter F (N := 3) 0
    let b := simpleRootCharacter F (N := 3) 1
    let κ := cutoffKernel hG hi D hK hρ
    let Λ := truncation hG hi D hK hρ
    let σ := reverseParameter F 3
    let θ := adelicPointsIso F e
    let C := ConvergesAt hG hi D hK hρ
    ∃ (x : AdelicGroupPoints F (groupScheme (Fin 3) (CommRingCat.of F)))
      (T : V (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin 3)))),
      ω a T = r + 2 ∧ ω b T = r ∧ ω a (H x) = r + 1 ∧ ω b (H x) = r + 1 ∧ σ T ≠ T ∧
      κ {a} T (fun _ => 1) x = 1 ∧ κ {b} (σ T) (fun _ => 1) (θ x) = 1 ∧
      κ {b} T (fun _ => 1) (θ x) = 0 ∧
      C T (fun _ => 1) x ∧ C (σ T) (fun _ => 1) (θ x) ∧
      Λ T (fun _ => 1) x = Λ (σ T) (fun _ => 1) (θ x)

end Langlands.Endoscopy.Truncation
