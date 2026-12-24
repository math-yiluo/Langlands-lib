import Langlands.Covering.KazhdanPatterson.KPJointJordanLinear
import Langlands.Covering.KazhdanPatterson.KPJointJordanLift
import Langlands.Covering.KazhdanPatterson.KPJointFullSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCoverOrbit

/-! # Local additive cancellation on adèlic covering Jordan orbits -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
open scoped Classical Matrix.Norms.Operator NNReal
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Global Global.GeneralLinearGroupPoints Global.AdelicGroupPoints
  Global.PrimitiveAdelicHeight Global.AdelicBlockDeterminantCharacter
open KPArchRadial KTheory BaseChange JacquetLanglands TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
    (P : ArchimedeanPlaceModel K 𝕜) {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
    (C : KPTraceCoverData hζ 2 0)
local notation "w" => P.place
local notation "I" => NumberField.InfinitePlace K
local notation "L" => InfiniteCompletion K w
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "G" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "d₀" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
local notation "J" => jordanDilation K w
local notation "O" => jordanAdeleOrbit K
local notation "H" => jordanCompact K
local notation "R" => AdelicGL.finite K 2
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

/-- The representative of a covering Jordan orbit with determinant norm one. -/
def jordanCoverRepresentative (a : Kˣ) (x : Adeles K × (↥H)) : E :=
  (d₀).symm (1,jordanCoverOrbit C a x)
local notation "Z" => jordanCoverRepresentative C

theorem continuous_jordanCoverRepresentative (a : Kˣ) : Continuous (Z a) :=
  (d₀).symm.continuous.comp (continuous_const.prodMk (continuous_jordanCoverOrbit C a))

theorem projection_jordanCoverRepresentative (a : Kˣ) (x : Adeles K × (↥H)) :
    p (Z a x) = (O a x).val := by
  have he : d₀ (Z a x) = (1,jordanCoverOrbit C a x) := (d₀).apply_symm_apply _
  rw [kpTraceCoverSplit_apply] at he
  obtain ⟨hn,hq⟩ := Prod.mk.inj he
  rw [← kpSplitCentreQuotientProjection_val_of_normOne D hr _ hn,hq,projection_jordanCoverOrbit]

private theorem finite_jordanDilation (a : Kˣ) (x : Adeles K) (k : H) (z : L) :
    R (O a (J z * x,k)).val = R (O a (J 0 * x,k)).val := by
  have hs : R (jordanAdeleShear K (J z * x)).val = R (jordanAdeleShear K (J 0 * x)).val := by
    apply Units.ext
    ext i j
    rw [AdelicGL.finite_apply,AdelicGL.finite_apply]
    fin_cases i <;> fin_cases j <;> rfl
  simp only [jordanAdeleOrbit,Subgroup.coe_mul,map_mul,hs]

theorem exists_jordanCover_factors (a : Kˣ) (x : Adeles K) (hx : infiniteProjection K w x ≠ 0)
    (k : H) : ∃ (u : U) (b : (L) ≃ₜ+ 𝕜) (γ : 𝕜 → G) (y : B),
      IsJordanLift P C (jordanModelScalar P a) u γ ∧
        ∀ z, Z a (J z * x,k) = (γ (b z)).val * y.val := by
  obtain ⟨u,b,hb⟩ := model_jordanDilation P a x hx k
  let r := fun z => Z a (J z * x,k)
  obtain ⟨⟨g,y⟩,hy⟩ := (coverAssembly D C.levels C.proj).onto (r 0)
  rw [coverAssembly_apply] at hy
  have hm (z : L) : r z * y.val⁻¹ ∈ G := by
    change R (p (r z * y.val⁻¹)) = 1
    have hg : R (p g.val) = 1 := g.property
    have hz : R (p (r z)) = R (p (r 0)) := by
      simp only [r,projection_jordanCoverRepresentative,finite_jordanDilation P a x k z]
    rw [map_mul,map_mul,hz,← hy,map_mul,map_mul,hg,one_mul,map_inv,map_inv,mul_inv_cancel]
  let γ := fun z : 𝕜 => (⟨r (b.symm z) * y.val⁻¹,hm _⟩ : G)
  have he (z : 𝕜) (v : I) : (γ z).val.right (.inr v) =
      kpAdelicGLEval 2 (.inr v) (O a (J (b.symm z) * x,k)).val := by
    change (r (b.symm z) * y.val⁻¹).right (.inr v) = _
    rw [← kpAdelicGLEval_kpNumberFieldAdelicProjection,map_mul,map_mul,map_inv,map_inv,
      ← ofFinite_finiteProjection D y,finiteCoord_infinite,inv_one,mul_one]
    rw [show r (b.symm z) = Z a (J (b.symm z) * x,k) from rfl,projection_jordanCoverRepresentative]
  refine ⟨u,b,γ,y,⟨?_,?_,?_⟩,?_⟩
  · have hc : Continuous r := (continuous_jordanCoverRepresentative C a).comp
      (((continuous_jordanDilation K w).mul continuous_const).prodMk continuous_const)
    exact ((hc.comp b.symm.continuous).mul continuous_const).subtype_mk _
  · intro z
    rw [he,hb,b.apply_symm_apply]
  · intro v hv z
    rw [he,he,map_zero]
    exact eval_jordanDilation_other P a x k _ (fun h => hv (Sum.inr.inj h)) _
  · intro z
    change r z = r (b.symm (b z)) * y.val⁻¹ * y.val
    rw [b.symm_apply_apply,inv_mul_cancel_right]

private local instance : MeasurableSpace (InfiniteCompletion K w) := borel _
private local instance : BorelSpace (InfiniteCompletion K w) := ⟨rfl⟩
private local instance : MeasurableSpace 𝕜 := borel _
private local instance : BorelSpace 𝕜 := ⟨rfl⟩
variable {C} {he : Even n} (d : SignedTransferData P C he)
    [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]
    (σ : Measure (InfiniteCompletion K P.place)) [σ.IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {t : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
local notation "A" => kpJointSplitSource α (signedJointSource P μ s)

theorem signed_cover_jordanCancellation (hd : HasRadialModel (d.T w))
    (hu : d.D.HasUnitaryTriangles) (ht : kpJointFiniteData C f t)
    (h : let l := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) l.1 + s.coeff * placeMass P μ (unitaryLaw P) l.2 = 0)
    {a : Kˣ} {v : Lˣ} (ha : v ^ n = infiniteIdeleProjection K w (diagonalUnits K a)) :
    JordanArchCancellation K w σ (coverJordanAdeleTest C (kpJointCoverTest d.T A t) a) := by
  intro x hx k
  obtain ⟨u,b,γ,y,hγ,hy⟩ := exists_jordanCover_factors P C a x hx k
  rw [jordanModelScalar,← ha,map_pow] at hγ
  obtain ⟨hi,hz⟩ := hγ.signed_cancel d α (σ.map b) μ s h hd hu
  have hb : AEMeasurable b σ := b.continuous.measurable.aemeasurable
  have hf (z : L) : coverJordanAdeleTest C (kpJointCoverTest d.T A t) a (J z * x,k) =
      jointTransfer d.T A (γ (b z)) * finiteCoverTensor D C.ε.val⁻¹ t y := by
    change kpJointFullCoverTest d.T A t (Z a (J z * x,k)) = _
    rw [hy]
    exact ht.cover_factors d.T A (γ (b z)) y
  simp only [hf]
  refine ⟨((integrable_map_measure hi.aestronglyMeasurable hb).mp hi).mul_const _, ?_⟩
  rw [integral_mul_const,← integral_map hb hi.aestronglyMeasurable,hz,zero_mul]

end Langlands.KazhdanPatterson.RankTwoMoments
