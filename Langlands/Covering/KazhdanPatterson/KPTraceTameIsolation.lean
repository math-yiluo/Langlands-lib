import Langlands.Covering.KazhdanPatterson.KPTraceLinearWord
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace

/-! # Isolation of genuine discrete summands by tame word traces -/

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

/-- Genuine discrete summands with a common nonzero vector fixed by all the
outside compact subgroups. The index is independent of the test operators. -/
abbrev tameTraceIndex
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (_ : Set (Submodule ℂ (Lp ℂ 2 ν))), Type := by
  let := C.topology
  intro ν hν B
  exact {X : Submodule ℂ (Lp ℂ 2 ν) // X ∈ B ∧
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
    ∃ x ∈ X, x ≠ 0 ∧ ∀ w : W, ∀ g ∈ (C.tameSplit w.val (hv w)).lift.range,
      kpL2RightAction ν hν (kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs g) x = x}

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

/-- The selected linear compression weight equals the sum over the genuine
spherical fibre if all the word traces agree with a common normalization. -/
theorem tameWordIsolation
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
    ∀ {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}, IsTraceClass T → (∀ x, T x ∈ discretePart π) →
    (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) →
    (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x) →
    (∀ l : List (W × Fin (r + 2) × Bool), kpTraceLinearWordTrace A d s l =
      q * operatorTrace (kpDiscreteWordOperator (G := G) hν μt j hc U hU f l ∘L T)) →
    let u := fun X : C.tameTraceIndex V hv hν B => fun w : W =>
      C.tameParameter w.val (hv w) hν (μt w) (ϖ w) X.val
    HasSum (fun X : kpTraceFiber (kpTraceSatakeFamily u) i => q * kpDiscreteTraceWeight B T X.val.val)
      (kpLinearTraceWeight A d s i.val) := by
  intro top ν hν hfin G S t tg t₂ sc ms bs μt hμt ϖ j hc U hU f π B hB ho hd T hT hr hg hfix he u
  obtain ⟨hb, ht⟩ := C.tameWordTrace V hv hν μt ϖ hB ho hd hT hr hg hfix
  let J := C.tameTraceIndex V hv hν B
  have hw : kpTraceWordComparison u (fun k => kpLinearTraceWeight A d s k.val)
      (fun X => q * kpDiscreteTraceWeight B T X.val) := by
    constructor
    · intro w k
      refine ⟨∫ g, ‖f w k g‖ ∂μt w, fun X hx => ?_⟩
      exact hb X.val (right_ne_zero_of_mul hx) w k
    intro l
    refine ⟨_, (kpTraceLinearWord_hasSum A d s ha hA l).2, ?_⟩
    rw [he l]
    let c := fun X => kpDiscreteTraceWeight B T X *
      (l.map (heckeLetters (fun w : W => C.tameParameter w.val (hv w) hν (μt w) (ϖ w) X))).prod
    have hz (X) (h : X ∉ Set.range (Subtype.val : J → _)) : c X = 0 := by
      have hn : kpDiscreteTraceWeight B T X = 0 := by
        by_contra hn
        obtain ⟨hx, hX⟩ := kpDiscreteTraceWeight_support hB hg hn
        exact h ⟨⟨X, hx, hX, kpDiscreteTraceWeight_fixed (G := G) hν j U hB hg hfix hn⟩, rfl⟩
      unfold c
      rw [hn, zero_mul]
    have hs := (Subtype.val_injective.hasSum_iff hz).mpr (ht l)
    exact (hs.mul_left q).congr_fun fun X => mul_assoc _ _ _
  exact hw.fiber i

end Langlands.KazhdanPatterson.KPTraceCoverData
