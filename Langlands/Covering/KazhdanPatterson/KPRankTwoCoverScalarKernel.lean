import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarClasses
import Langlands.Covering.KazhdanPatterson.KPTraceGoodCriterion

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
open GeneralLinear (scalar)

/-- Conjugation on a fibre above a central element factors through the abelianization. -/
theorem conjugate_mul_swap {G H : Type*} [Group G] [Group H] (p : G →* H)
    (hz : p.ker ≤ Subgroup.center G) (x : G) (hx : ∀ g, Commute (p x) g) (a b : G) :
    (a * b)⁻¹ * x * (a * b) = (b * a)⁻¹ * x * (b * a) := by
  let z (c : G) := c⁻¹ * x * c * x⁻¹
  have h (c : G) : z c ∈ Subgroup.center G := by
    apply hz
    simp only [z,MonoidHom.mem_ker,map_mul,map_inv]
    rw [mul_assoc _ (p x) (p c), (hx (p c)).eq, inv_mul_cancel_left,mul_inv_cancel]
  have he (c : G) : c⁻¹ * x * c = z c * x := (inv_mul_cancel_right _ _).symm
  have hm (c d : G) : (c * d)⁻¹ * x * (c * d) = z c * z d * x := by
    calc
      _ = d⁻¹ * (c⁻¹ * x * c) * d := by group
      _ = z c * z d * x := by
        rw [he c,← mul_assoc, Subgroup.mem_center_iff.mp (h c) d⁻¹, mul_assoc (z c),
          mul_assoc (z c), he d, ← mul_assoc]
  rw [hm,hm,Subgroup.mem_center_iff.mp (h b) (z a)]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "Y" => LeftQuotient Δ
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (N) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X₀" => RationalGL K 2
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "P" => kpNumberFieldAdelicProjection D
open NormalizedTwoCocycle.Extension (inl projection)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- For rank two and twist zero the rational central scalar condition is an exact power condition. -/
theorem scalarLift_central_iff (a : Kˣ) :
    σ (scalar a) ∈ Subgroup.center E ↔ ∃ b : Kˣ, b ^ n = a := by
  change a ∈ kpTraceRationalCentralScalars σ ↔ _
  rw [WeilHilbertSymbol.kpTraceRationalCentralScalars_eq hζ 0 C.hc C.ρ C.hJ C.s C.hs C.hcoeff
    (by decide : 0 < 2) σ (hσ), mem_kpTraceCentralScalars]
  norm_num

theorem not_good_of_scalar_nonpower (a : Kˣ) (ha : ¬ ∃ b : Kˣ, b ^ n = a) :
    ¬ IsGoodCoverElement P (σ (scalar a)) := by
  intro h
  apply ha
  apply (scalarLift_central_iff C a).mp
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply h g
  rw [hσ]
  exact (adelic_scalar_central a _).symm

/-- Class kernel of a rational scalar on the ordinary quotient of the cover projection. -/
def coverScalarKernel (u : M → ℂ) (a : Kˣ) : Y → ℂ :=
  projectedClassKernel Δ p (hop).surjective τ u (scalarClass a)

theorem coverScalarKernel_mk (u : M → ℂ) (a : Kˣ) (g : N) :
    coverScalarKernel C u a (leftQuotientMap Δ g) = coverConjugatorTest C (scalar a) u g := by
  obtain ⟨b,rfl⟩ := (hop).surjective g
  rw [coverScalarKernel,projectedClassKernel_mk (hop).surjective kpTraceNormOneEmbedding_range
    (coverRational_projection C) C.periodProjection_central,coverConjugatorTest,Function.comp_apply,
    liftedConjugate_mk _ C.periodProjection_central]
  exact tsum_scalarClass a (fun x => u (b⁻¹ * τ x * b))

theorem continuous_coverScalarKernel (u : C_c(M, ℂ)) (a : Kˣ) :
    Continuous (coverScalarKernel C u a) := by
  rw [(leftQuotient_isOpenQuotientMap Δ).isQuotientMap.continuous_iff]
  exact (u.continuous.comp (continuous_liftedConjugate (hop).surjective C.periodProjection_central
    (hop) (τ (scalar a)))).congr fun g => (coverScalarKernel_mk C u a g).symm

theorem coverConjugatorTest_scalar_swap (u : M → ℂ) (a : Kˣ) (g t : N) :
    coverConjugatorTest C (scalar a) u (g * t) = coverConjugatorTest C (scalar a) u (t * g) := by
  obtain ⟨b,rfl⟩ := (hop).surjective g
  obtain ⟨c,rfl⟩ := (hop).surjective t
  simp only [coverConjugatorTest,Function.comp_apply,← map_mul,liftedConjugate_mk _ C.periodProjection_central]
  exact congrArg u (conjugate_mul_swap p C.periodProjection_central _ (by
    rw [coverRational_projection]; exact normOne_scalar_central a) b c)

/-- A nonpower scalar has a nontrivial eigenvalue under some right translation. -/
theorem exists_coverScalarTranslation (a : Kˣ) (ha : ¬ ∃ b : Kˣ, b ^ n = a)
    (u : M → ℂ) (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε u) :
    ∃ t : N, ∃ w : ℂ, w ≠ 1 ∧ ∀ y : Y,
      coverScalarKernel C u a (rightTranslate Δ t y) = w * coverScalarKernel C u a y := by
  obtain ⟨t,w,hw,ht⟩ := exists_badLiftTranslation C (scalar a) (not_good_of_scalar_nonpower C a ha) u hu
  refine ⟨t.val,w,hw,fun y => ?_⟩
  obtain ⟨g,rfl⟩ := show ∃ g, leftQuotientMap Δ g = y from Quotient.exists_rep y
  change coverScalarKernel C u a (leftQuotientMap Δ (g * t.val)) = _
  rw [coverScalarKernel_mk,coverScalarKernel_mk,coverConjugatorTest_scalar_swap]
  simpa only [Subgroup.coe_one,one_pow,one_mul] using ht 1 g

theorem scalarPower_conjugate (b : Kˣ) (g : M) :
    g⁻¹ * τ (scalar (b ^ n)) * g = τ (scalar (b ^ n)) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
  have hc := Subgroup.mem_center_iff.mp ((scalarLift_central_iff C _).mpr ⟨b,rfl⟩) x
  simp only [MonoidHom.comp_apply,← map_inv,← map_mul,mul_assoc,← hc,inv_mul_cancel_left]

theorem coverScalarKernel_power (u : M → ℂ) (b : Kˣ) (y : Y) :
    coverScalarKernel C u (b ^ n) y = u (τ (scalar (b ^ n))) := by
  obtain ⟨g,rfl⟩ := show ∃ g, leftQuotientMap Δ g = y from Quotient.exists_rep y
  rw [coverScalarKernel_mk,coverConjugatorTest,Function.comp_apply,liftedConjugate]
  exact congrArg u (scalarPower_conjugate C b _)

theorem mem_cover_scalarIndices_power (u : C_c(M, ℂ)) (b : Kˣ) :
    b ^ n ∈ scalarIndices (coveringClasses C u) ↔ u (τ (scalar (b ^ n))) ≠ 0 := by
  rw [mem_scalarIndices,coveringClasses,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨x,hx,g,hg⟩
    rw [mk_eq_scalarClass.mp hx,scalarPower_conjugate C] at hg
    exact hg
  · exact fun h => ⟨scalar (b ^ n),rfl,1,by simpa using h⟩

theorem integral_coverScalarKernel_nonpower {ν : Measure Y}
    (hν : ∀ t, MeasurePreserving (rightTranslate Δ t) ν ν)
    (a : Kˣ) (ha : ¬ ∃ b : Kˣ, b ^ n = a)
    (u : M → ℂ) (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε u) :
    ∫ y, coverScalarKernel C u a y ∂ν = 0 := by
  obtain ⟨t,w,hw,ht⟩ := exists_coverScalarTranslation C a ha u hu
  have hi := (hν t).integral_comp (rightTranslate Δ t).toMeasurableEquiv.measurableEmbedding
    (coverScalarKernel C u a)
  simp only [ht,integral_const_mul] at hi
  exact (mul_eq_zero.mp (show (w - 1) * (∫ y, coverScalarKernel C u a y ∂ν) = 0 by
    rw [sub_mul,one_mul,hi,sub_self])).resolve_left (sub_ne_zero.mpr hw)

end Langlands.KazhdanPatterson.RankTwoMoments
