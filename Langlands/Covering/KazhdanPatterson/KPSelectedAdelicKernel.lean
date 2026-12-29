import Langlands.Covering.KazhdanPatterson.KPSelectedCoverIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceLevelIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSupport

/-! # The adelic kernel of a full covering test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.UnitaryOccurrence KPArchRadial
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Y" => kpFiniteAdelicCover D
local notation "Z" => (D).cocycle.Extension
local notation "A" => InfiniteAdelicGL K (r+1)
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
local notation "s" => C.traceInfiniteMap hr h1
local notation "p" => C.traceInfiniteProjection

/-- Finite component obtained by removing the lift of the infinite projection. -/
def traceFinitePart (z : Z) : Y :=
  ⟨(s (p z))⁻¹ * z, by
    change p ((s (p z))⁻¹ * z) = 1
    rw [map_mul, map_inv, C.traceInfiniteProjection_section, inv_mul_cancel]⟩

local notation "b₀" => C.traceFinitePart hr h1

private theorem traceProduct_left (a : A) (b : Y) :
    (p (s a * b.val), b₀ (s a * b.val)) = (a,b) := by
  have hb : p b.val = 1 := b.property
  have he : p (s a * b.val) = a := by
    rw [map_mul, C.traceInfiniteProjection_section, hb, mul_one]
  refine Prod.ext he (Subtype.ext ?_)
  change (s (p (s a * b.val)))⁻¹ * (s a * b.val) = b.val
  rw [he, inv_mul_cancel_left]

/-- Infinite section and finite subgroup coordinates on the full cover. -/
def traceProductHomeomorph : A × Y ≃ₜ Z where
  toFun z := s z.1 * z.2.val
  invFun z := (p z, b₀ z)
  left_inv z := C.traceProduct_left hr h1 z.1 z.2
  right_inv z := mul_inv_cancel_left (s (p z)) z
  continuous_toFun := ((C.continuous_traceInfiniteMap hr h1).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have hp : Continuous p := (AdelicGL.infinite K (r+1)).continuous.comp
      (kpNumberFieldAdelicProjection_continuous D C.levels C.proj)
    exact hp.prodMk ((((C.continuous_traceInfiniteMap hr h1).comp hp).inv.mul continuous_id).subtype_mk _)

/-- The product of the two commuting actions, with its properness and surjectivity. -/
def traceProductAssembly : ProductAssembly A Y Z where
  hom := {
    toFun := fun z => s z.1 * z.2.val
    map_one' := by change s 1 * 1 = 1; rw [map_one,one_mul]
    map_mul' := by
      intro x y
      have hc := C.traceInfiniteMap_commute hr h1 y.1 x.2.val x.2.property
      change s (x.1 * y.1) * (x.2.val * y.2.val) = _
      rw [map_mul, mul_assoc, ← mul_assoc (s y.1), hc.eq, mul_assoc, ← mul_assoc (s x.1)] }
  proper := (C.traceProductHomeomorph hr h1).isProperMap
  onto := (C.traceProductHomeomorph hr h1).surjective

local notation "q" => C.traceProductAssembly hr h1

theorem traceProductAssembly.arch (a : A) : (q).arch a = s a := mul_one _
theorem traceProductAssembly.finite (b : Y) : (q).finite b = b.val := by
  change s 1 * b.val = b.val
  rw [map_one, one_mul]

variable (V : Finset (FinitePlace K))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "F" => fun u => finiteCoverTensor D C.ε.val⁻¹ (C.selectedCoverFactors V u)
variable (g : SmoothCompactKernel K (r+1))

/-- Smooth archimedean kernel times the finite tensor in section coordinates. -/
def selectedAdelicKernel (u : ∀ v, (G) v → ℂ) (z : Z) : ℂ :=
  g.val.val (p z) * (F u) (b₀ z)

theorem selectedAdelicKernel.factors (u : ∀ v, (G) v → ℂ) :
    (q).Factors (C.selectedAdelicKernel hr h1 V g u) g.val.val (F u) := by
  intro a b
  exact congrArg (fun z : A × Y => g.val.val z.1 * (F u) z.2) (C.traceProduct_left hr h1 a b)

theorem selectedAdelicKernel.antiGenuine (u : ∀ v, (G) v → ℂ) :
    kpTraceAntiGenuine (inl (D).cocycle) C.ε (C.selectedAdelicKernel hr h1 V g u) := by
  intro a z
  let y : Y := ⟨inl (D).cocycle a, by
    change AdelicGL.infinite K (r+1) (kpNumberFieldAdelicProjection D (inl (D).cocycle a)) = 1
    rw [kpNumberFieldAdelicProjection_inl, map_one]⟩
  obtain ⟨⟨t,b⟩,rfl⟩ := (q).onto z
  have hy : inl (D).cocycle a * (q).hom (t,b) = (q).hom (t,y*b) := by
    rw [← (q).mul, ← (q).mul, map_mul, traceProductAssembly.finite C hr h1 y, mul_assoc]
  have he := selectedAdelicKernel.factors C hr h1 V g u
  rw [hy, he, he]
  have hf : (F u) (y*b) = ((C.ε.val a)⁻¹ : ℂˣ) * (F u) b := by
    simp [finiteCoverTensor, y, mul_assoc, mul_left_comm]
  rw [hf, mul_left_comm]

local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
private local instance : T2Space Y := by
  have := finiteAdelicGL_t2Space K (r+1)
  exact (finiteProjection_cover D C.levels C.proj).t2Space
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
private local instance : SecondCountableTopology Y := by
  have := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

private local instance : SecondCountableTopology A := infiniteGL_secondCountableTopology K (r+1)
open scoped Matrix.Norms.Operator in
private local instance : LocallyCompactSpace A := by
  let : LocallyCompactSpace (ArchimedeanMatrix K (r+1)) := inferInstanceAs
    (LocallyCompactSpace (Fin (r+1) → Fin (r+1) → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace (ArchimedeanGL K (r+1)) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K (r+1))).locallyCompactSpace
  exact (archimedeanGLCoordinates K (r+1)).toHomeomorph.isOpenEmbedding.locallyCompactSpace

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

include hv hV in
theorem selectedAdelicKernel.regular :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    ∀ (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z) →
    Continuous (C.selectedAdelicKernel hr h1 V g (fun v => u v)) ∧
      HasCompactSupport (C.selectedAdelicKernel hr h1 V g (fun v => u v)) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  intro u hu
  obtain ⟨hf,hf'⟩ := C.selectedCover_regular V hv hV S u hu
  exact (selectedAdelicKernel.factors C hr h1 V g (fun v => u v)).test
    (ArchimedeanGL.continuous K (r+1) g.val) g.property hf hf'

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
  (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (β : Measure (InfiniteAdelicGL K (r+1))) [β.IsHaarMeasure]

/-- Product Haar relative to the covering Haar measure. -/
def traceProductScale : ℝ := (q).scale β η (coverHaarMeasure cov)

theorem traceProductScale_pos : 0 < C.traceProductScale hr h1 η β :=
  (q).scale_pos β η (coverHaarMeasure cov)

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
local notation "R" => kpL2BoundedAction hν
local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- The full test before the label projection is a single adelic integral. -/
theorem fullTraceTest_integral (x : Lp ℂ 2 ν) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z) →
    C.fullTraceTest hr h1 V S β ν hν m u g x =
      ((C.selectedCoverMass V hv hV S η m : ℂ) * C.traceProductScale hr h1 η β) •
        kpTraceCoverIntegral D C.levels C.proj C.rationalLift hν
          (C.selectedAdelicKernel hr h1 V g (fun v => u v)) x := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm u hu
  have hf := C.selectedCover_regular V hv hV S u hu
  have hk := selectedAdelicKernel.regular C hr h1 V g hv hV S u hu
  have hg := (ArchimedeanGL.continuous K (r+1) g.val).integrable_of_hasCompactSupport (μ := β) g.property
  have hp := (q).product_integral β η (coverHaarMeasure cov) R
    (fun a v => (kpL2RightTranslate ν hν a).norm_map v)
    (continuous_kpL2RightAction_orbit hν hLift C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property)) _ hg _ (hf.1.integrable_of_hasCompactSupport hf.2)
      _ hk.1 (selectedAdelicKernel.factors C hr h1 V g (fun v => u v)) x
  simp only [traceProductAssembly.arch, traceProductAssembly.finite] at hp
  rw [C.fullTraceTest_finite V hν hv hV S η hr h1 β g x m u hu, mul_smul]
  exact congrArg ((C.selectedCoverMass V hv hV S η m : ℂ) • ·) hp

end KPTraceCoverData
end Langlands.KazhdanPatterson
