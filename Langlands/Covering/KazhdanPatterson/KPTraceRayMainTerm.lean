import Langlands.Covering.KazhdanPatterson.KPTraceRayValues

/-! # Decay of finite-dimensional main terms on Siegel rays -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicSiegelFactors
open _root_.CategoryTheory _root_.AlgebraicGeometry Filter Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus
open scoped CategoryTheory.MonObj NNReal

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {j : T₀ ⟶ T}

/-- One strictly increasing simple root is enough for strict growth of the modulus. -/
theorem one_lt_siegelModulus_of_chamber (hT : IsSplitTorus T.toGrp) (a : intrinsicSubgroup F T₀)
    (ha : a ∈ weakSimpleRootChamber F T₀ T j G i ν 1)
    (ha' : ∃ α : simpleRelativeRoots i ν, 0 < characterLog F T₀.toGrp a.val (j ≫ α.val)) :
    1 < siegelModulus F G T i ν T₀ j a := by
  classical
  let : Fintype (simpleRelativeRoots i ν) := (hT.finite_simpleRelativeRoots i ν).fintype
  obtain ⟨e,he,hprod⟩ := exists_simpleRoot_exponents (G := G) i ν j hT
  let b (α : simpleRelativeRoots i ν) : ℝ≥0 := normCharacter F T₀ (j ≫ α.val) a.val
  obtain ⟨α,hα⟩ := ha'
  have hα' : 1 < b α := by
    have h : (1 : ℝ≥0ˣ) < normCharacter F T₀ (j ≫ α.val) a.val := by
      apply (log_unit_lt_log_unit_iff _ _).mp
      rw [Units.val_one,NNReal.coe_one,Real.log_one]
      exact hα
    exact h
  have hb (β : simpleRelativeRoots i ν) : 1 ≤ b β := ha _ β.property
  rw [← coe_siegelModulusNN,siegelModulusNN,hprod]
  rw [← NNReal.coe_one, NNReal.coe_lt_coe]
  exact (one_lt_pow₀ hα' (he α)).trans_le (Finset.single_le_prod
    (f := fun β => b β ^ e β) (fun β _ => one_le_pow₀ (hb β)) (Finset.mem_univ α))

theorem tendsto_sqrt_siegelModulus_of_chamber (hT : IsSplitTorus T.toGrp)
    (a : intrinsicSubgroup F T₀) (ha : a ∈ weakSimpleRootChamber F T₀ T j G i ν 1)
    (ha' : ∃ α : simpleRelativeRoots i ν, 0 < characterLog F T₀.toGrp a.val (j ≫ α.val)) :
    Tendsto (fun l : ℕ => Real.sqrt (siegelModulus F G T i ν T₀ j (a ^ l))) atTop atTop := by
  have h := one_lt_siegelModulus_of_chamber hT a ha ha'
  apply Real.tendsto_sqrt_atTop.comp
  refine (tendsto_pow_atTop_atTop_of_one_lt h).congr ?_
  intro l
  induction l with
  | zero =>
    rw [pow_zero, pow_zero]
    apply mul_left_cancel₀ (siegelModulus_pos i ν j a).ne'
    rw [← siegelModulus_mul i ν j hT,mul_one,mul_one]
  | succ l ih => rw [pow_succ, pow_succ, siegelModulus_mul i ν j hT, ih]

end Langlands.Global.AdelicSiegelFactors
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors
local notation "H" => normOneSubgroup K S
local notation "Γ" => rationalNormOneSubgroup K S
local notation "Y" => NormOneRationalQuotient K S
local notation "p₁" => kpTraceNormProjection C.datum (Nat.succ_ne_zero r)
open PositiveRealTorus

/-- On a nontrivial positive ray, the main term has finite translation span
and the remainder is locally bounded along the ray. -/
def TraceRayApproximation (t : E) (f g : E → ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  Continuous g ∧
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun l : ℕ => fun x => g (t ^ l * x)))) ∧
  ∀ W : Set E, IsCompact W → ∃ M : ℝ, ∀ l : ℕ, ∀ x ∈ W, ‖f (t ^ l * x) - g (t ^ l * x)‖ ≤ M

theorem TraceRayApproximation.decay :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ f : Q → ℂ, Continuous f → (z : Q → ℂ) =ᵐ[ν] f →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ S)
      (nu : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (j : T₀ ⟶ T)
      (hsetup : IsSiegelAlgebraicSetup K S T i nu T₀ j) (a : intrinsicSubgroup K T₀),
      (∀ l : ℕ, a ^ l ∈ weakSimpleRootChamber K T₀ T j S i nu 1) →
      (∃ α : simpleRelativeRoots i nu, 0 < characterLog K T₀.toGrp a.val (j ≫ α.val)) →
    ∀ t : E, π t = (hsetup.positiveNormOneMap K S T i nu T₀ j a).val →
    ∀ g, C.TraceRayApproximation t (fun x => f (q x)) g →
    ∀ W : Set E, IsCompact W → TendstoUniformlyOn (C.traceRayValues (fun l => t ^ l)
      (fun l => siegelModulus K S T i nu T₀ j (a ^ l)) g) 0 atTop W := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin hne z hz f hf he T i nu T₀ j hsetup a ha ha' t ht g hg
  obtain ⟨hc,hfin',hb⟩ := hg
  have hs := C.traceRayValues_small ν hν hne z hz f hf he T i nu T₀ j hsetup a ha ha'
    (fun l => t ^ l) (by intro l; rw [map_pow,ht,map_pow,Subgroup.coe_pow])
  exact C.traceRayValues_tendstoUniformlyOn _ _ _ _ hs
    (tendsto_sqrt_siegelModulus_of_chamber hsetup.1.1.1 a (by simpa using ha 1) ha')
    hc _ hfin' (fun l => Submodule.subset_span (Set.mem_range_self l)) hb

end Langlands.KazhdanPatterson.KPTraceCoverData
