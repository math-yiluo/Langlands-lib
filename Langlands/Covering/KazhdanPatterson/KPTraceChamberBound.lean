import Langlands.Covering.KazhdanPatterson.KPTraceRayMainTerm
import Langlands.Analysis.PositiveChamberDescent

/-! # Polynomial bounds from decay along fundamental rays -/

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

/-- The square root of the modulus dominates the exponential of the sum
of the half logarithms, even when the set of simple roots is empty. -/
theorem exp_sum_halfLog_le_sqrt_siegelModulus [Fintype (simpleRelativeRoots i ν)]
    (hT : IsSplitTorus T.toGrp) (a : intrinsicSubgroup F T₀)
    (ha : ∀ α : simpleRelativeRoots i ν, 0 ≤ characterLog F T₀.toGrp a.val (j ≫ α.val) / 2) :
    Real.exp (∑ α : simpleRelativeRoots i ν, characterLog F T₀.toGrp a.val (j ≫ α.val) / 2) ≤
      Real.sqrt (siegelModulus F G T i ν T₀ j a) := by
  classical
  obtain ⟨e,he,hprod⟩ := exists_simpleRoot_exponents (G := G) i ν j hT
  apply Real.le_sqrt_of_sq_le
  rw [pow_two,← Real.exp_add,← Finset.sum_add_distrib,Real.exp_sum,
    ← coe_siegelModulusNN,siegelModulusNN,hprod,NNReal.coe_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
  intro α _
  let b : ℝ≥0ˣ := normCharacter F T₀ (j ≫ α.val) a.val
  have hb : 0 < ((b : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr b.ne_zero)
  have hl : 0 ≤ Real.log ((b : ℝ≥0) : ℝ) := by
    have h : 0 ≤ Real.log ((b : ℝ≥0) : ℝ) / 2 := ha α
    linarith
  rw [add_halves,NNReal.coe_pow]
  change Real.exp (Real.log ((b : ℝ≥0) : ℝ)) ≤ ((b : ℝ≥0) : ℝ) ^ e α
  rw [Real.exp_log hb]
  exact le_self_pow₀ ((Real.one_le_exp_iff.mpr hl).trans_eq (Real.exp_log hb)) (he α)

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

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

open AdelicSubgroupPoints AdelicSiegelFactors
open PositiveRealTorus

/-- Finite span for the nonnegative powers of a lifted ray. -/
def TraceRaySpanFinite (t : E) (g : E → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range
    (fun l : ℕ => fun x => g (t ^ l * x))))

variable (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ kpLinearScheme K (r+1))
  (nu : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (j : T₀ ⟶ T)
local notation "I" => simpleRelativeRoots i nu
local notation "A" => intrinsicSubgroup K T₀
local notation "J" => (positiveMap K S T i T₀ j).toMonoidHom
local notation "δ" => siegelModulus K S T i nu T₀ j
local notation "u" => (fun (α : I) (a : A) => characterLog K T₀.toGrp a.val (j ≫ α.val) / 2)
include i

/-- A finite translation span and a bounded error in each maximal direction
upgrade local bounds to polynomial bounds of every degree relative to the
square root of the modulus. -/
theorem traceChamberBound [Fintype I] (hsetup : IsSiegelAlgebraicSetup K S T i nu T₀ j) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ f : Q → ℂ, Continuous f → (z : Q → ℂ) =ᵐ[ν] f →
    ∀ (a : I → A) (t : I → E) (g : I → E → ℂ),
      (∀ α, 1 ≤ u α (a α)) → (∀ α β, β ≠ α → u β (a α) = 0) →
      (∀ α (l : ℕ), a α ^ l ∈ weakSimpleRootChamber K T₀ T j S i nu 1) →
      (∀ α, π (t α) = J (a α)) → (∀ α, Continuous (g α)) →
      (∀ α, C.TraceRaySpanFinite (t α) (g α)) →
      (∀ W : Set (AdelicGroupPoints K S), IsCompact W → ∃ B : ℝ, 0 ≤ B ∧
        ∀ α (x : chamberPoints u J π W), (∀ β, u β x.val.1 ≤ u α x.val.1) →
          ‖f (q x.val.2) - g α x.val.2‖ ≤ B) →
    ∀ Ω : Set (AdelicGroupPoints K S), IsCompact Ω →
      (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : chamberPoints u J π Ω,
        (∑ α, u α x.val.1) ≤ R → ‖f (q x.val.2)‖ ≤ B) →
    ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : chamberPoints u J π Ω,
      ‖f (q x.val.2)‖ * (1 + ∑ α, u α x.val.1) ^ d ≤ B * Real.sqrt (δ x.val.1) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin hne z hz f hf he a t g ha hoff hch ht hc hg herr Ω hΩ hlow d
  let s : A → ℝ := fun b => Real.sqrt (δ b)
  have hu : ∀ α b c, u α (b * c) = u α b + u α c := by
    intro α b c
    simp only [Subgroup.coe_mul,characterLog_mul]
    rw [← add_div]
    rfl
  have hs (b : A) : 0 < s b := Real.sqrt_pos.mpr (siegelModulus_pos i nu j b)
  have hm (b c : A) : s (b * c) = s b * s c := by
    unfold s
    rw [siegelModulus_mul i nu j hsetup.1.1.1,Real.sqrt_mul (siegelModulus_pos i nu j b).le]
  have hd := hasRayDescent_chamberPoints u J π Ω a t s (f ∘ q) g hΩ hu ha hoff ht hs hm herr
  refine hd.exists_bound_of_exp (fun x => Finset.sum_nonneg (fun α _ => x.property.1 α))
    (fun x => exp_sum_halfLog_le_sqrt_siegelModulus hsetup.1.1.1 _ x.property.1)
    (fun _ _ => hs _) hlow ?_ d
  intro α
  have hp := (kpCoverProjection_isLocalHomeomorph C.datum C.levels C.proj).continuous
  have happ : C.TraceRayApproximation (t α) (f ∘ q) (g α) :=
    ⟨hc α,hg α,chamberPoints_ray_error u J π a t (f ∘ q) g hp hu ha hoff ht herr α⟩
  have hpos : 0 < characterLog K T₀.toGrp (a α).val (j ≫ α.val) := by
    have h : 1 ≤ characterLog K T₀.toGrp (a α).val (j ≫ α.val) / 2 := ha α
    linarith
  have hdec := TraceRayApproximation.decay C ν hν hne z hz f hf he T i nu T₀ j hsetup
    (a α) (hch α) ⟨α,hpos⟩ (t α) (ht α) (g α) happ
  apply hasSampleContraction_of_tendsto
  · let V := Submodule.span ℂ (Set.range (fun l : ℕ => fun x => g α (t α ^ l * x)))
    have : FiniteDimensional ℂ V := hg α
    refine Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.mpr ?_)
    rintro _ ⟨l,rfl⟩
    have hv : (fun x => g α (t α ^ l * x)) ∈ V := Submodule.subset_span (Set.mem_range_self l)
    change (fun x => g α (t α ^ l * x) / (s (a α ^ l) : ℂ)) ∈ V
    convert V.smul_mem (s (a α ^ l) : ℂ)⁻¹ hv using 1
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · intro x
    exact (hdec {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)

end Langlands.KazhdanPatterson.KPTraceCoverData
