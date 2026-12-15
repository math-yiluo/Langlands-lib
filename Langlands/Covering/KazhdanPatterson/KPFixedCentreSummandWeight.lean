import Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSphericalChange
import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum
import Langlands.Covering.KazhdanPatterson.KPTraceCutOperator
import Langlands.Analysis.OperatorTraceOrthogonalCompression

/-! # Diagonal weights of central tests in the discrete trace sum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.Analysis Langlands.UnitaryOccurrence
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

section Compression
variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  {Γ : Subgroup H} {t : KPTraceCentralTest Γ} {dg : Measure H}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : Representation ℂ H E} {T : E →L[ℂ] E} {X : Submodule ℂ E} [CompleteSpace X]
  {R : H →* (X →L[ℂ] X)}

/-- The integral identity for a bounded operator on the ambient space,
without any trace or range assumptions. -/
def IsKPCutIntegral (t : KPTraceCentralTest Γ) (dg : Measure H)
    (π : Representation ℂ H E) (T : E →L[ℂ] E) : Prop :=
  ∀ x, T x = ∫ g, t.cut g • π g x ∂dg

/-- The diagonal block of an integrated operator on an invariant subspace
integrates the restricted action. -/
theorem kpCut_orthogonalCompression
    (hT : IsKPCutIntegral t dg π T)
    (hr : ∀ g (x : X), (R g x : E) = π g x) (x : X) :
    orthogonalCompression X T x = ∫ g, t.cut g • R g x ∂dg := by
  have he : T x.val = X.subtypeₗᵢ (∫ g, t.cut g • R g x ∂dg) := by
    rw [hT x.val, ← X.subtypeₗᵢ.integral_comp_comm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
      exact congrArg (fun y : E => t.cut g • y) (hr g x).symm)
  change X.orthogonalProjectionOnto (T x.val) = _
  rw [he]
  exact X.orthogonalProjectionOnto_mem_subspace_eq_self _

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {p : (Πʳ i, [G i, K i]) →* H} {f : ∀ i, G i → ℂ}

private theorem kpWeight_eq_compression {B : Set (Submodule ℂ E)} (hx : X ∈ B) :
    kpDiscreteTraceWeight B T X = operatorTrace (orthogonalCompression X T) := by
  unfold kpDiscreteTraceWeight
  have hclosed : IsClosed (X : Set E) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  rw [dite_eq_left ⟨hx,hclosed⟩]
  rfl

/-- A trace-class ambient cutoff operator gives trace values for all its
closed invariant summands, with the original full test product. -/
theorem HasKPTestProduct.weight (hp : HasKPTestProduct p t.full f)
    (hT : IsKPCutIntegral t dg π T) (ht : IsTraceClass T)
    (hr : ∀ g (x : X), (R g x : E) = π g x) {B : Set (Submodule ℂ E)} (hx : X ∈ B) :
    HasKPTraceValue p t R dg f (kpDiscreteTraceWeight B T X) := by
  refine ⟨t,orthogonalCompression X T,rfl,rfl,hp,kpCut_orthogonalCompression hT hr,
    (operatorTrace_orthogonalCompression_add X T ht).1,?_⟩
  exact (kpWeight_eq_compression hx).symm

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace H]
variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (hsur : Function.Surjective p)

include hc hΓ hsur in
/-- A trace value computed using another representative already determines the
weight, even without a trace-class hypothesis on the ambient operator. -/
theorem HasKPTestProduct.weight_eq (hp : HasKPTestProduct p t.full f)
    (hT : IsKPCutIntegral t dg π T)
    (hr : ∀ g (x : X), (R g x : E) = π g x) {B : Set (Submodule ℂ E)} (hx : X ∈ B)
    {v : ℂ} (hv : HasKPTraceValue p t R dg f v) : kpDiscreteTraceWeight B T X = v := by
  rw [kpWeight_eq_compression hx]
  exact (hv.realized hc hΓ hsur hp rfl rfl _ (kpCut_orthogonalCompression hT hr)).2

open HarmonicAnalysis Hecke Hecke.HeckeAlgebra TraceFormula.RestrictedTensor
variable [∀ i, TopologicalSpace (G i)]
variable (hp : Continuous p) (hn : ∀ g y, ‖R g y‖ = ‖y‖)
  (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)] [LocallyCompactSpace (G i)]
  [SecondCountableTopology (G i)] [MeasurableSpace (G i)] [BorelSpace (G i)]
  [TotallyDisconnectedSpace (G i)] (μ : Measure (G i)) [μ.IsHaarMeasure]
  (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (G i) V} (hρ : IsAdmissible ρ)
  (hsep : OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) ρ)

include hc hn hp hsur hΓ hsep hρ μ hJ in
/-- A summand without fixed vectors at a place with a left invariant factor
has zero diagonal weight. -/
theorem HasKPTestProduct.weight_zero (ht : HasKPTestProduct p t.full f)
    (hT : IsKPCutIntegral t dg π T)
    (hr : ∀ g (x : X), (R g x : E) = π g x) {B : Set (Submodule ℂ E)} (hx : X ∈ B)
    (hf : ∀ k : J, ∀ x, f i ((k : G i) * x) = f i x)
    (hd₀ : Module.finrank ℂ (fixedVectors ρ J.toSubgroup) = 0) : kpDiscreteTraceWeight B T X = 0 := by
  rw [kpWeight_eq_compression hx, ht.zero_of_no_fixed hc hΓ hsur hp hn i μ J hJ hρ hsep hf hd₀ _
    (kpCut_orthogonalCompression hT hr), operatorTrace_zero]

end Compression

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpSplitCentreQuotientAction D ν hν

/-- Inclusion intertwines the descended action with that on the ambient quotient. -/
theorem kpSummandQuotientAction_val {X : Submodule ℂ H}
    (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) (g : M) (x : X) :
    (kpSummandQuotientAction D ν hν X hX g x : H) = π g x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
  rfl

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

set_option maxHeartbeats 1500000 in
/-- The diagonal weight of each irreducible summand is a trace value for the
same product on the split centre quotient. No sphericity is needed. -/
theorem KPTraceCentralTest.RealizesCut.summandWeight
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {Γ : Subgroup M} [DiscreteTopology Γ] {t : KPTraceCentralTest Γ}
    {dg : Measure M} [dg.IsHaarMeasure] [dg.IsMulRightInvariant] {T : H →L[ℂ] H} (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    {F : ∀ i, (D.localCocycle i).Extension → ℂ}
    (hp : HasKPTestProduct ((q).comp D.coverMap) t.full F)
    {B : Set (Submodule ℂ H)} {X : Submodule ℂ H} (hx : X ∈ B)
    (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) :
    letI : CompleteSpace X := hX.1.completeSpace_coe
    HasKPTraceValue ((q).comp D.coverMap) t (kpSummandQuotientAction D ν hν X hX) dg F
      (kpDiscreteTraceWeight B T X) := by
  let : CompleteSpace X := hX.1.completeSpace_coe
  exact hp.weight («π» := π) hT.1 ht (kpSummandQuotientAction_val hX) hx

end Langlands.KazhdanPatterson
