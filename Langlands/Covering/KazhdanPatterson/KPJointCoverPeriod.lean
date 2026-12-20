import Langlands.Covering.KazhdanPatterson.KPJointPeriodMeasure
import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodKernel
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSplit
import Langlands.Covering.KazhdanPatterson.KPTraceProjectionMeasure

/-! # The covering period on the norm-one quotient -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero r
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
private local instance : T2Space (N) := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K (r+1)
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩

/-- The projection kernel after dividing by the positive scalars is central. -/
theorem periodProjection_central : (p).ker ≤ Subgroup.center M := by
  intro z hz
  let a := (d).symm (1,z)
  have ha : d a = (1,z) := (d).apply_symm_apply _
  rw [kpTraceCoverSplit_apply] at ha
  have hq : q a = z := congrArg Prod.snd ha
  have hn : kpNumberFieldAdelicProjection D a ∈ N := congrArg Prod.fst ha
  have hker : a ∈ (kpNumberFieldAdelicProjection D).ker := by
    rw [MonoidHom.mem_ker, ← kpSplitCentreQuotientProjection_val_of_normOne D hr a hn,
      hq, MonoidHom.mem_ker.mp hz]
    rfl
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) y
  rw [← hq, ← map_mul, ← map_mul, kpNumberFieldAdelicProjection_ker_commute D a hker b]

theorem periodProjection_map : (Γ).map p = Δ := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨g,rfl⟩,rfl⟩,rfl⟩
    exact ⟨g,(kpSplitCentreQuotientProjection_rational D σ hσ hr g).symm⟩
  · rintro ⟨g,hg⟩
    exact ⟨q (σ g),⟨_,⟨g,rfl⟩,rfl⟩,Subtype.ext
      ((kpSplitCentreQuotientProjection_rational D σ hσ hr g).trans hg)⟩

/-- Projection of the covering rational quotient onto the ordinary norm-one quotient. -/
def periodProjection : X → Y := kpPeriodProjection p Γ Δ C.periodProjection_map

local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "hpr" => isProperMap_kpSplitCentreQuotientProjection D C.levels C.proj hr
  (fun a => Subtype.ext a.property)

private theorem closed_of_discrete {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (S : Subgroup H) [DiscreteTopology S] :
    IsClosed (S : Set H) := Subgroup.isClosed_of_discreteTopology

theorem periodProjection_proper [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))] :
    IsProperMap C.periodProjection :=
  kpPeriodProjection.proper p Γ Δ C.periodProjection_map hpr (closed_of_discrete Δ)

/-- Integrate the covering kernel diagonal using the ordinary norm-one measure. -/
def coveringPeriod (f : M → ℂ) (B : Set Y) : ℂ :=
  kpProjectedPeriod p Γ Δ C.periodProjection_map (hop).surjective (ordinaryPeriodMeasure K r) f B

variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [MeasurableSpace (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift))]
    [BorelSpace (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift))]

theorem periodProjection_preserving {α : Measure M} (hα : C.ProjectionMeasure (δ₀) α)
    {τ : Measure X} (hτ : IsCompatible Γ α Measure.count τ) :
    MeasurePreserving C.periodProjection τ (ordinaryPeriodMeasure K r) :=
  kpPeriodProjection.measurePreserving p Γ Δ C.periodProjection_map
    (kpTraceProjection_injOn D σ hσ hr) hpr (closed_of_discrete Δ)
    hα.2.2 hτ ordinaryPeriodMeasure_compatible

theorem coveringPeriod_eq_preimage {α : Measure M} (hα : C.ProjectionMeasure (δ₀) α)
    {τ : Measure X} (hτ : IsCompatible Γ α Measure.count τ)
    (f : C_c(M, ℂ)) {B : Set Y} (hB : MeasurableSet B) :
    C.coveringPeriod f B = ∫ x in C.periodProjection ⁻¹' B,
      twistedKernelDiagonal Γ (MonoidHom.id M) (fun _ h => h) f x ∂τ :=
  kpProjectedPeriod.eq_preimage p Γ Δ C.periodProjection_map (hop).surjective
    C.periodProjection_central hop (C.periodProjection_preserving hα hτ) f hB

end Langlands.KazhdanPatterson.KPTraceCoverData
