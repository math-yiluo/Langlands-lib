import Langlands.Covering.KazhdanPatterson.KPTraceTameFixed
import Langlands.Covering.KazhdanPatterson.KPTraceFibreLift

/-! # Isolation of the fixed-centre fibre for the covering tensor operator -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

variable (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ

open Langlands.Automorphic Langlands.TraceFormula CompletionPadic KPSphericalCuspidalFamily
variable [CompactSpace (AdeleQuotient K)]
private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
set_option maxRecDepth 8192

/-- The weighted sum of compression traces on a family indexed independently
of the test. The index may already impose both Satake and central conditions. -/
def CompressionSum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Type} (B : Set (Submodule ℂ E)) (X : J → Submodule ℂ E) (T : E →L[ℂ] E) (q a : ℂ) : Prop :=
  HasSum (fun i => q * kpDiscreteTraceWeight B T (X i)) a

theorem CompressionSum.exists_ne_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : Type} {B : Set (Submodule ℂ E)} {X : J → Submodule ℂ E}
    {T : E →L[ℂ] E} {q a : ℂ} (h : CompressionSum B X T q a) (ha : a ≠ 0) :
    ∃ i, kpDiscreteTraceWeight B T (X i) ≠ 0 := by
  by_contra! hn
  apply ha
  unfold CompressionSum at h
  simp only [hn,mul_zero] at h
  exact h.unique hasSum_zero

local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum

/-- Word identities for a tensor operator fixed outside the chosen places give
an expansion on the Satake fibre with the additional central condition. -/
theorem tensorCentralIsolation
    (A : Lp ℂ 2 (canonicalMeasure K GLG) →L[ℂ] Lp ℂ 2 (canonicalMeasure K GLG))
    (d : KPLinearIndex K r → ℝ) (s : ℝ) (q : ℂ)
    (ha : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r,
      canonicalL2LocalAction K r v g (A x) = A x)
    (hA : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L A ∘L (Cusp).subtypeL))
    (i : kpTraceLinearIndex r V)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let S := fun w : W => C.tameSplit w.val (hv w)
    let t : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S w).t2Space
    let sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
    let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μt w) (U w) (hU w) (ϖ w)
    let π := kpL2RightAction ν hν
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart π →
    ∀ {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} [MeasurableSpace M] {μ₀ : Measure M}
      {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {Y F : M → ℂ},
    kpTraceTensorOperator C.datum C.rationalLift hν Ω C.ε.val μ₀ Y F T →
    ∀ {R : Finset (KTheory.NumberFieldPlace K)}, (∀ w : W, Sum.inl w.val ∉ R) →
    C.TameFixed R hν T →
    (∀ l : List (W × Fin (r + 2) × Bool), kpTraceLinearWordTrace A d s l =
      q * operatorTrace (kpDiscreteWordOperator (G := G) hν μt j hc U hU f l ∘L T)) →
    let u := fun X : C.tameTraceIndex V hv hν B => fun w : W =>
      C.tameParameter w.val (hv w) hν (μt w) (ϖ w) X.val
    let X := fun Z : kpTraceFiber (kpTraceSatakeFamily u) i => Z.val.val
    CompressionSum B (fun Z : kpTraceCentralIndex hν Ω X => X Z.val) T q
      (kpLinearTraceWeight A d s i.val) := by
  intro top ν hν hfin G S t tg t₂ sc ms bs μt hμt ϖ j hc U hU f π B hB ho hd T _ μ₀ Ω Y F hT R hR hf he u X
  obtain ⟨_,ht,hr,hz,hg,_⟩ := hT
  have hs := C.tameWordIsolation V A d s q ha hA i hv hν μt ϖ hB ho hd ht hr hg
    (fun w g hg => hf w.val (hR w) (hv w) g hg) he
  exact kpDiscreteTraceWeight_hasSum_central (X := X) (ε := C.ε.val) hz
    (fun Z => Z.val.property.2.1) hs

end Langlands.KazhdanPatterson.KPTraceCoverData
