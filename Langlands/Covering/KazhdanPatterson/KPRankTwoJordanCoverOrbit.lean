import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanIdeleTwist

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
open scoped commutatorElement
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
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "A" => Adeles K
local notation "P" => kpNumberFieldAdelicProjection D
open NormalizedTwoCocycle.Extension (inl projection)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "W" => jordanLiftShear C
local notation "S" => jordanSection K
local notation "H" => jordanCompact K
local notation "i" => inl (D).cocycle
local notation "ι" => (q).comp (i)
local notation "L" => liftedConjugate p (hop).surjective
local notation "χ" => jordanIdeleTwist C

/-- The lifted Jordan family on all adèles, with no idèle character inserted. -/
def jordanCoverOrbit (a : Kˣ) (x : A × (↥H)) : M :=
  L (τ (scalar a) * W x.1) x.2.val
local notation "O" => jordanCoverOrbit C

theorem continuous_jordanCoverOrbit (a : Kˣ) : Continuous (O a) :=
  (continuous_liftedConjugate_prod (hop).surjective C.periodProjection_central hop).comp
    ((continuous_const.mul ((continuous_jordanLiftShear C).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem projection_jordanCoverOrbit (a : Kˣ) (x : A × (↥H)) :
    p (O a x) = jordanAdeleOrbit K a x := by
  rw [jordanCoverOrbit,projection_liftedConjugate,map_mul,coverRational_projection,
    projection_jordanLiftShear]
  rfl

/-- The compactly supported part of a covering Jordan section test. -/
def coverJordanAdeleTest (f : M → ℂ) (a : Kˣ) (x : A × (↥H)) : ℂ := f (O a x)

theorem coverJordanAdeleTest_continuous_compact (f : C_c(M, ℂ)) (a : Kˣ) :
    Continuous (coverJordanAdeleTest C f a) ∧ HasCompactSupport (coverJordanAdeleTest C f a) :=
  ⟨f.continuous.comp (continuous_jordanCoverOrbit C a),
    hasCompactSupport_jordanAdeleOrbit K (hop).continuous a (projection_jordanCoverOrbit C a)
      f.hasCompactSupport⟩

private theorem conj_scalar {G : Type*} [Group G] {x y z : G} (hz : z ∈ Subgroup.center G)
    (h : ⁅x,y⁆ = z) : y⁻¹ * x * y = z * x := by
  calc
    _ = y⁻¹ * z * y * x := by rw [← h,commutatorElement_def]; group
    _ = _ := by rw [Subgroup.mem_center_iff.mp hz y⁻¹,mul_assoc z,inv_mul_cancel,mul_one]

private theorem jordanLift_conj_section (a : Kˣ) (t : Ideles K) (y : E)
    (hy : P y = (S t).val.val) :
    (q y)⁻¹ * τ (jordanElement a) * q y =
      ι (jordanIdeleSymbol C a t) * (τ (scalar a) * W t.val) := by
  have hp : p (q y) = (S t).val := Subtype.ext
    ((kpSplitCentreQuotientProjection_val_of_normOne D hr y
      (show P y ∈ N by rw [hy]; exact (S t).val.property)).trans hy)
  have hs : (q y)⁻¹ * τ (scalar a) * q y = ι (jordanIdeleSymbol C a t) * τ (scalar a) := by
    have hc := jordanScalarSymbol_commutator C a y
    rw [hy] at hc
    change ⁅σ (scalar a),y⁆ = i (jordanIdeleSymbol C a t) at hc
    have he := conj_scalar ((D).cocycle.inl_mem_center _) hc
    simpa only [MonoidHom.comp_apply,map_mul,map_inv] using congrArg (q) he
  have hw : (q y)⁻¹ * τ (splitShear 1) * q y = W t.val := by
    rw [← jordanLiftShear_rational C,map_one,jordanLiftShear_conj C t _ hp,mul_one]
  rw [jordanElement,map_mul,← mul_assoc (ι _),← hs,← hw]
  group

theorem jordanCoverOrbit_idele (a : Kˣ) (t : Ideles K) (k : H) :
    L (τ (jordanElement a)) ((S t).val * k.val) =
      ι (jordanIdeleSymbol C a t) * O a (t.val,k) := by
  obtain ⟨y,hy⟩ := kpNumberFieldAdelicProjection_surjective D (S t).val.val
  have hp : p (q y) = (S t).val := Subtype.ext
    ((kpSplitCentreQuotientProjection_val_of_normOne D hr y
      (show P y ∈ N by rw [hy]; exact (S t).val.property)).trans hy)
  have hz : ι (jordanIdeleSymbol C a t) ∈ Subgroup.center M := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    simp only [MonoidHom.comp_apply,← map_mul,
      Subgroup.mem_center_iff.mp ((D).cocycle.inl_mem_center _) x]
  obtain ⟨u,hu⟩ := (hop).surjective k.val
  rw [← hp,liftedConjugate_mul _ C.periodProjection_central,jordanLift_conj_section C a t y hy]
  change L _ k.val = ι _ * L _ k.val
  rw [← hu,liftedConjugate_mk _ C.periodProjection_central,
    liftedConjugate_mk _ C.periodProjection_central,← mul_assoc u⁻¹,
    Subgroup.mem_center_iff.mp hz u⁻¹]
  simp only [mul_assoc]

/-- The character occurs only in the idèle coordinate. -/
theorem coverJordanAdeleTest_idele {f : M → ℂ} (hf : kpTraceAntiGenuine ι C.ε f)
    (a : Kˣ) (t : Ideles K) (k : H) :
    jordanSectionTest (coverConjugatorTest C (jordanElement a) f) (t,k) =
      χ a t * coverJordanAdeleTest C f a (t.val,k) := by
  change f (L _ ((S t).val * k.val)) = _
  rw [jordanCoverOrbit_idele,hf]
  rfl

/-- Jordan elements with power scalar are good even before dividing by the split centre. -/
theorem good_jordanElement_power (x : Kˣ) :
    IsGoodCoverElement P (σ (jordanElement (x^n))) := by
  intro y hy
  let a := x^n
  have hc : Commute (P y) (AdelicGL.rational K 2 (scalar a)) := (adelic_scalar_central a _).symm
  have h1 : Commute (P y) (splitShear 1) := by
    rw [hσ,jordanElement,map_mul,rational_splitShear,map_one] at hy
    unfold Commute SemiconjBy at hy
    rwa [← mul_assoc,hc.eq,mul_assoc,mul_assoc,mul_right_inj] at hy
  have hs : Commute (P y) (P (σ (splitShear (n : K)⁻¹))) := by
    rw [hσ,rational_splitShear]
    apply jordanCoordinates_commute h1
    unfold Commute SemiconjBy
    rw [splitShear_mul,splitShear_mul,add_comm]
  have hm : ⁅σ (splitShear (n : K)⁻¹),y⁆ ∈ (P).ker := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact hs.symm
  have hn := pow_mul_eq_mul_pow_of_commutator_mem_center n
    (kpNumberFieldAdelicProjection_ker_le_center D hm)
    (kpNumberFieldAdelicProjection_ker_pow D (fun z => Subtype.ext z.property) _ hm)
  have he : splitShear (n : K)⁻¹ ^ n = splitShear (1 : K) := by
    apply kpTraceNormOneEmbedding_injective
    rw [map_pow,jordanAdeleShear_rational,jordanAdeleShear_rational,jordanAdeleShear_pow,
      ← map_nsmul,nsmul_eq_mul,mul_inv_cancel₀ (NeZero.ne _)]
  rw [← map_pow,he] at hn
  rw [jordanElement,map_mul]
  exact Commute.mul_right (Subgroup.mem_center_iff.mp
    ((scalarLift_central_iff C _).mpr ⟨x,rfl⟩) y) hn.symm

end Langlands.KazhdanPatterson.RankTwoMoments
