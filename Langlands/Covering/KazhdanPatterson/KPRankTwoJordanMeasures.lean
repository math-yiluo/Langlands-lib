import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCentralizer
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDiagonalMeasures
import Langlands.Global.TriangularRationalQuotientCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open scoped Classical NNReal
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.Global
  Langlands.Global.NormOneIdeleClass Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.GeneralLinearGroupPoints
open private splitShear_norm from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitSupport
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "R₀" => kpTraceNormOneEmbedding F 2
local notation "Z" => jordanCentralizer F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "v" => IdeleAbsoluteValue.full F
local notation "I" => normOneIdeles F

/-- The determinant norm in Jordan coordinates depends only on the scalar. -/
theorem determinantNorm_jordanCoordinates (u : Ideles F) (t : Adeles F) :
    determinantNorm F 2 (jordanCoordinates (u, Multiplicative.ofAdd t)) = v u ^ 2 := by
  change determinantNorm F 2 (AdelicGL.scalar F 2 u * splitShear t) = _
  rw [map_mul,determinantNorm_scalar,splitShear_norm,mul_one]

/-- Scalar and additive parameters inside the norm-one group. -/
def jordanNormOne (x : (↥I) × Adeles F) : Z :=
  ⟨⟨jordanCoordinates (x.1.val, Multiplicative.ofAdd x.2), by
    change determinantNorm F 2 _ = 1
    rw [determinantNorm_jordanCoordinates,show v x.1.val = 1 from x.1.property,one_pow]⟩,⟨_,rfl⟩⟩

theorem continuous_jordanNormOne : Continuous (jordanNormOne F) := by
  have hu : Continuous (fun x : (↥I) × Adeles F => AdelicGL.scalar F 2 x.1.val) :=
    (AdelicGL.scalar F 2).continuous.comp (continuous_subtype_val.comp continuous_fst)
  exact (hu.mul (continuous_splitShear.comp continuous_snd)).subtype_mk _ |>.subtype_mk _

theorem jordanNormOne_bijective : Function.Bijective (jordanNormOne F) := by
  constructor
  · intro x y he
    have h : (x.1.val, Multiplicative.ofAdd x.2) = (y.1.val, Multiplicative.ofAdd y.2) :=
      jordanCoordinates_injective (congrArg (fun z : Z => z.val.val) he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun t => t.2.toAdd) h)
  intro y
  obtain ⟨⟨u,t⟩,he⟩ := (show y.val.val ∈ jordanCoordinates.range from y.property)
  have hd : determinantNorm F 2 y.val.val = 1 := y.val.property
  rw [← he] at hd
  change determinantNorm F 2 (jordanCoordinates (u, Multiplicative.ofAdd t.toAdd)) = 1 at hd
  rw [determinantNorm_jordanCoordinates] at hd
  have hu : u ∈ I := Units.ext ((pow_eq_one_iff_of_nonneg
    (show 0 ≤ (v u).val from bot_le) (by decide : (2 : ℕ) ≠ 0)).mp (congrArg Units.val hd))
  exact ⟨(⟨u,hu⟩,t.toAdd),Subtype.ext (Subtype.ext he)⟩

theorem rational_jordanCoordinates (a : Fˣ) (b : F) :
    AdelicGL.rational F 2 (jordanCoordinates (a, Multiplicative.ofAdd b)) =
      jordanCoordinates (diagonalUnits F a, Multiplicative.ofAdd (algebraMap F (Adeles F) b)) := by
  change AdelicGL.rational F 2 (GeneralLinear.scalar a * splitShear b) =
    AdelicGL.scalar F 2 (diagonalUnits F a) * splitShear (algebraMap F (Adeles F) b)
  rw [map_mul,rational_splitShear]
  exact congrArg (· * splitShear (algebraMap F (Adeles F) b)) (kpTraceNormOneEmbedding_scalar a)

/-- Simultaneous reduction by a principal idèle and a principal adèle. -/
theorem compactSpace_jordanCentralizerQuotient : CompactSpace (LeftQuotient Λ) := by
  obtain ⟨C,hC,hC₁,hcov⟩ := exists_isCompact_fundamentalSet F
  obtain ⟨D,hD,hadd⟩ := AdelicGroupPoints.exists_isCompact_algebraMap_add_mem F
  let f : C × D → Z := fun x => jordanNormOne F (⟨x.1.val,hC₁ x.1.property⟩,x.2.val)
  have hf : Continuous f := (continuous_jordanNormOne F).comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let := isCompact_iff_compactSpace.mp hC
  let := isCompact_iff_compactSpace.mp hD
  have him : leftQuotientMap Λ '' range f = univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨y,rfl⟩ := LeftCosetSpace.mk_surjective Λ q
    obtain ⟨⟨u,t⟩,rfl⟩ := (jordanNormOne_bijective F).surjective y
    obtain ⟨a,ha⟩ := hcov _ u.property
    obtain ⟨b,hb⟩ := hadd t
    let l := jordanCoordinates (a, Multiplicative.ofAdd b)
    let z : Z := ⟨R₀ l,⟨_,(rational_jordanCoordinates F a b).symm⟩⟩
    have hz : z ∈ Λ := ⟨l,rfl⟩
    let x : C × D := (⟨_,ha⟩,⟨_,hb⟩)
    have he : f x = z * jordanNormOne F (u,t) := by
      apply Subtype.ext
      apply Subtype.ext
      change jordanCoordinates (diagonalUnits F a * u.val, Multiplicative.ofAdd
        (algebraMap F (Adeles F) b + t)) = AdelicGL.rational F 2 l * jordanCoordinates (u.val,Multiplicative.ofAdd t)
      unfold l
      rw [rational_jordanCoordinates, ← map_mul]
      rfl
    exact ⟨_,⟨x,he⟩,LeftCosetSpace.mk_subgroup_mul Λ ⟨z,hz⟩ _⟩
  apply isCompact_univ_iff.mp
  rw [← him]
  exact (isCompact_range hf).image (LeftCosetSpace.continuous_mk Λ)

private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]

theorem nonempty_jordanMeasures [LocallyCompactSpace N] [SecondCountableTopology N]
    (μN : Measure (N)) [μN.IsHaarMeasure] [μN.IsMulRightInvariant] :
    Nonempty (CommonCentralizerMeasures Δ Z μN) := by
  have hc := twistedCentralizer_jordanElement F 1
  rw [← hc]
  obtain ⟨m⟩ := nonempty_twistedGeometricMeasures_of_commutative (μG := μN) (Γ := Δ)
    (θ := MonoidHom.id _) (δ := R₀ (jordanElement 1)) (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
    continuous_id (by
      rw [hc]
      exact fun x y => Subtype.ext (jordanCentralizer_commute F x.property y.property).eq)
  exact ⟨⟨m.centralizer,m.rightInvariant,m.finiteOnCompacts,m.openPos,m.orbital,m.rational,
    m.orbital_compatible,m.rational_compatible⟩⟩

theorem jordanMeasures_finite {μN : Measure (N)} (m : CommonCentralizerMeasures Δ Z μN) :
    m.rational univ ≠ ⊤ := by
  let := compactSpace_jordanCentralizerQuotient F
  let := m.rational_compatible.regular
  exact isCompact_univ.measure_lt_top.ne

end Langlands.KazhdanPatterson.RankTwoMoments
