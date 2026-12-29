import Langlands.Stabilization.Local.TwistedPatching
import Langlands.Stabilization.Local.OrbitalExtensionProof
import Langlands.Stabilization.Local.EpsilonMapProof
import Langlands.Stabilization.Local.EpsilonGermProof
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching

/-! # From equisingular expansions to the global defect -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Classical Filter _root_.Topology
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

private theorem stable_domain (hs : TwistedSupportStatement.{0}) (B : StableCoordinates X)
    (f : X.tests.Q) : f ∈ tests t B.param.P.value ↔ Admissible t f := by
  change f ∈ tests t B.coord.P.value ↔ _
  rw [(hs (Epsilon.exceptional ordinaryShalikaLaws) B.coord).2.2 t f]
  by_cases h : Special t
  · have fibre (e) (he : e ∈ thetaF X) :
        semisimpleFibre (M := X) B.coord.P (B.coord.P.value e) =
          {s | TwistedSemisimple X.α s ∧ geometricConjugate X.α e s} := by
      ext s
      exact and_congr_right fun hss => eq_comm.trans (B.param.classes e s he.1 hss)
    simp only [exceptional, h, ↓reduceIte]
    constructor
    · intro hf _ e he
      rw [← fibre e he]
      exact hf _ ⟨e, he, rfl⟩
    · rintro hf _ ⟨e, he, rfl⟩
      rw [fibre e he]
      exact hf h e he
  · simp [exceptional, h, Admissible]

omit [CharZero F] in
private theorem eval_supported (A : StableCoordinates M) {U : Set A.param.T}
    (i : Regular M.α) (hi : A.coord.index i ∈ U) :
    M.tests.eval i ∈ supportedOn M.tests A.coord.index U := by
  apply le_iSup (fun c : U => geometricAt M.tests
    (Endoscopy.Weighted.classFilter A.coord.index c.val)) ⟨A.coord.index i, hi⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hf
  exact hw (show i ∈ A.coord.index ⁻¹' W from
    (show A.coord.index i ∈ W from mem_of_mem_nhds hW))

private def RegularGerms (L : SourceLevi X M) (A : StableCoordinates M)
    (D : Dist M.tests →ₗ[ℂ] ℂ) : Prop :=
  ∀ y, ∃ c : M.tests.Q, ∀ᶠ d in nearClasses M.tests A.coord.index {y},
    d ∈ regularSpan M.tests L.L.regular →
      D d = D (shalikaProjection M.tests A.coord.index {y} d) ∧ D d = d c

private theorem regular_germs (dim : TwistedDimensionStatement.{0})
    (he : TwistedEquisingularStatement) (hg : TwistedGermStatement)
    (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain)
    (hi : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (hj : LocalInductionHypotheses (GermPairAssertion Q) t L)
    (A : StableCoordinates M) (B : StableCoordinates X) (exp : Expansions dim C P Q A B)
    (f : tests t B.param.P.value) :
    RegularGerms L A ((C.E.integral C.stable - C.invariant.integral).flip f.val) := by
  intro y
  obtain ⟨z, ⟨S⟩⟩ := exp y
  obtain ⟨φ, _, hφ⟩ := (hg C P Q hi hj (A.centre dim y) (B.centre dim z) S).2.2
  refine ⟨φ f.val, ?_⟩
  have hf := hφ f.val f.property
  unfold GermCentre.near nearIn at hf
  exact (eventually_inf_principal.mp hf).mono fun _ h hd => h ((he L).2.2 hd)

omit [CharZero F] in
private theorem compact_eval (ev : Epsilon.EvaluationStatement.{0,0,0,0})
    (A : StableCoordinates M) (i : Regular M.α) (c : M.tests.Q) :
    (sourceChart M).almost.eval i ((sourceChart M).ofCompact c) = M.tests.eval i c := by
  obtain ⟨⟨R, hR⟩, h⟩ := ev (chart M) A.coord.index A.coord.param
  have hc := ((h R hR).2 _ (eval_supported A i (Set.mem_univ _))).2.2 c
  exact (DFunLike.congr_fun ((h R hR).1 i).symm ((chart M).orb.ofCompact c)).trans hc

omit [CharZero F] in
private theorem eval_height (i : Regular M.α) (a : HeightImage M.α)
    (x : (sourceChart M).almost.Q) (ht : (sourceChart M).ht i = a) :
    M.tests.eval i ((sourceChart M).component a x) = (sourceChart M).almost.eval i x := by
  change (sourceChart M).compact.eval i ((sourceChart M).component a x) = _
  simp [OrbitalChart.eval_component, HeightChart.point, ht]

omit [CharZero F] in
private theorem glue_regular (ev : Epsilon.EvaluationStatement.{0,0,0,0})
    (L : SourceLevi X M) (A : StableCoordinates M) (D : Dist M.tests →ₗ[ℂ] ℂ)
    (x : (sourceChart M).almost.Q) (hloc : RegularGerms L A D)
    (hout : ∃ K : Set A.param.T, IsCompact K ∧ ∀ i ∈ L.L.regular, A.coord.index i ∉ K →
      D (M.tests.eval i) = (sourceChart M).almost.eval i x) :
    ∃ c, ∀ i ∈ L.L.regular, D (M.tests.eval i) =
      (sourceChart M).almost.eval i (x + (sourceChart M).ofCompact c) := by
  let b := fun i : L.L.regular => D (M.tests.eval i.val) - (sourceChart M).almost.eval i.val x
  have supp : ∃ K : Set A.param.T, IsCompact K ∧ ∀ i, b i ≠ 0 → A.coord.index i.val ∈ K := by
    obtain ⟨K, hk, ha⟩ := hout
    refine ⟨K, hk, fun i hn => by_contra fun h => hn ?_⟩
    exact sub_eq_zero.mpr (ha _ i.property h)
  have loc : ∀ y, ∃ V : Set A.param.T, y ∈ V ∧ IsOpen V ∧ ∃ c : M.tests.Q,
      ∀ i : L.L.regular, A.coord.index i.val ∈ V → M.tests.eval i.val c = b i := by
    intro y
    obtain ⟨φ, hφ⟩ := hloc y
    have laws := ordinaryShalikaLaws M.tests A.param.T A.coord.index {y} (Set.finite_singleton y)
    obtain ⟨U, hU, h⟩ := (laws.2.1 _).mp hφ
    rw [nhdsSet_singleton] at hU
    obtain ⟨V, hV, ho, hy⟩ := mem_nhds_iff.mp (inter_mem hU (A.loc.eventually_eq y))
    let u : M.tests.Q := (sourceChart M).component (A.height y) x
    refine ⟨V, hy, ho, φ - u, ?_⟩
    intro i hi
    obtain ⟨hiU, hiH⟩ := hV hi
    have hd : D (M.tests.eval i.val) = M.tests.eval i.val φ :=
      (h (eval_supported A i.val hiU) (Submodule.subset_span ⟨i.val, i.property, rfl⟩)).2
    have ht : (sourceChart M).ht i.val = A.height y := (A.coord.param.factor i.val).trans hiH
    rw [map_sub, show M.tests.eval i.val u = _ from eval_height i.val _ x ht, ← hd]
  obtain ⟨c, hc⟩ := A.param.P.glue M.d (fun i : L.L.regular => i.val) b supp loc
  refine ⟨c, fun i hi => ?_⟩
  rw [map_add, compact_eval ev A]
  have h : M.tests.eval i c = D (M.tests.eval i) - (sourceChart M).almost.eval i x :=
    hc ⟨i, hi⟩
  rw [h]
  abel

private theorem fibre_formula (dim : TwistedDimensionStatement.{0})
    (hs : TwistedSupportStatement.{0}) (det : TwistedDetectionStatement.{0})
    (L : SourceLevi X M) (A : StableCoordinates M) (D : Dist M.tests →ₗ[ℂ] ℂ)
    (x : (sourceChart M).almost.Q) (hloc : RegularGerms L A D)
    (hr : ∀ i ∈ L.L.regular, (sourceChart M).almost.eval i x = D (M.tests.eval i))
    (y : A.param.T) (τ : Dist M.tests) (hτ : τ ∈ sourceOver M (A.param.fibre y)) :
    τ ((sourceChart M).component (A.height y) x) = D τ := by
  let u : M.tests.Q := (sourceChart M).component (A.height y) x
  have laws := ordinaryShalikaLaws M.tests A.param.T A.coord.index {y} (Set.finite_singleton y)
  obtain ⟨_, h⟩ := hloc y
  have hn := h.and (laws.2.2.1.2 u)
  let W := {i : Regular M.α | A.height (A.coord.index i) = A.height y}
  have hW : W ∈ regularNear M.tests A.coord.index {y} := by
    change W ∈ comap A.coord.index (𝓝ˢ {y})
    rw [nhdsSet_singleton]
    exact preimage_mem_comap (A.loc.eventually_eq y)
  obtain ⟨P, _, hp, _, hnear, him⟩ := (det dim hs L A.coord).2.2 y _ hn W hW
  have ht : τ ∈ (regularSpan M.tests P).map (shalikaProjection M.tests A.coord.index {y}) := by
    rw [him]
    exact hτ
  obtain ⟨d, hd, rfl⟩ := ht
  have hle : regularSpan M.tests P ≤ regularSpan M.tests L.L.regular :=
    Submodule.span_mono (Set.image_mono (fun _ hi => (hp hi).2))
  obtain ⟨he, hu⟩ := hnear hd
  have hg : Set.EqOn (Module.Dual.eval ℂ M.tests.Q u) D (M.tests.eval '' P) := by
    rintro _ ⟨i, hi, rfl⟩
    have hiH : (sourceChart M).ht i = A.height y := (A.coord.param.factor i).trans (hp hi).1
    exact (eval_height i _ x hiH).trans (hr _ (hp hi).2)
  exact hu.trans ((LinearMap.eqOn_span hg hd).trans (he (hle hd)).1)

private theorem extend_fibres (hs : TwistedSupportStatement.{0}) (A : StableCoordinates M)
    (D : Dist M.tests →ₗ[ℂ] ℂ) (x : (sourceChart M).almost.Q)
    (hf : ∀ y, ∀ τ ∈ sourceOver M (A.param.fibre y),
      τ ((sourceChart M).component (A.height y) x) = D τ)
    {R} (hR : A.coord.param.IsEvaluation R)
    (δ : Dist M.tests) (hδ : δ ∈ supportedOn M.tests A.coord.index Set.univ) :
    R δ x = D δ := by
  let R' : Dist M.tests →ₗ[ℂ] Module.Dual ℂ (sourceChart M).almost.Q := R
  refine Submodule.iSup_induction (fun y : (Set.univ : Set A.param.T) =>
    geometricAt M.tests (Endoscopy.Weighted.classFilter A.coord.index y.val))
    (motive := fun d => R' d x = D d) hδ ?_ ?_ ?_
  · intro y d hd
    change R d x = _
    rw [hR y.val d hd]
    apply hf y.val d
    change d ∈ sourceOver M (semisimpleFibre (M := M) A.coord.P y.val)
    rw [(hs (Epsilon.exceptional ordinaryShalikaLaws) A.coord).2.1 y.val]
    exact (le_iSup (fun c : ({y.val} : Set A.param.T) =>
      geometricAt M.tests (Endoscopy.Weighted.classFilter A.coord.index c.val)) ⟨y.val, rfl⟩) hd
  · simp
  · intro a b ha hb
    rw [map_add, map_add, LinearMap.add_apply, ha, hb]

set_option maxHeartbeats 600000 in
theorem twistedPatching : TwistedPatchingStatement := by
  intro dim hs det he hg hd ev F _ _ _ _ _ X M t L C P Q hi hj A B exp θ hout
  let Δ := C.E.integral C.stable - C.invariant.integral
  let ε := epsilon C B.coord
  have hinj : Function.Injective (Epsilon.values (chart M) L.L.regular) := by
    intro x x' h
    exact hd (chart M) A.coord.index L.L.regular (fun y => (det dim hs L A.coord).2.1 {y})
      x x' fun i hi => congrFun h ⟨i, hi⟩
  have hloc := regular_germs dim he hg C P Q hi hj A B exp
  have patch : ∀ f : tests t B.param.P.value, ∃ c, regularRow C f.val =
      Epsilon.values (chart M) L.L.regular (θ f.val + (sourceChart M).ofCompact c) := by
    intro f
    obtain ⟨c, hc⟩ := glue_regular ev L A (Δ.flip f.val) (θ f.val) (hloc f) (hout f.val f.property)
    exact ⟨c, funext fun i => hc i.val i.property⟩
  have hr : ∀ f, Epsilon.values (chart M) L.L.regular (ε f) = regularRow C f.val := by
    intro f
    obtain ⟨c, h⟩ := patch f
    change Epsilon.values (chart M) L.L.regular
      ((Epsilon.values (chart M) L.L.regular).leftInverse (regularRow C f.val)) = _
    rw [h, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj)]
  have fibre (f : tests t B.param.P.value) := fibre_formula dim hs det L A (Δ.flip f.val)
    (ε f) (hloc f) (fun i hi => congrFun (hr f) ⟨i, hi⟩)
  have real : Epsilon.Realizes (chart M) X.tests A.coord.index B.coord.index
      (exceptional t B.param.P.value) L.L.regular C.invariant.integral
      (C.E.integral C.stable) A.coord.param θ ε := by
    refine ⟨fun f i hi => congrFun (hr f) ⟨i, hi⟩, ?_, ?_, ?_,
      Epsilon.representatives (M := chart M) (B := X.tests) (q := B.coord.index)
        (X := exceptional t B.param.P.value) ε⟩
    · intro f x hx
      apply hinj
      exact (funext fun i : L.L.regular => hx i.val i.property).trans (hr f).symm
    · intro R hR f δ hδ
      exact extend_fibres hs A (Δ.flip f.val) (ε f) (fibre f) hR δ hδ
    · have inj : Function.Injective (sourceChart M).ofCompact := by
        intro c c' h
        apply (orbitalQuotient M.tests).2
        intro i
        exact (compact_eval ev A i c).symm.trans
          ((congrArg ((sourceChart M).almost.eval i) h).trans (compact_eval ev A i c'))
      refine ⟨(sourceChart M).ofCompact.leftInverse.comp
        (ε - θ.comp (tests t B.coord.P.value).subtype), fun f => ?_⟩
      obtain ⟨c, hc⟩ := patch f
      have h := hinj ((hr f).trans hc)
      change ε f = θ f.val + (sourceChart M).ofCompact
        ((sourceChart M).ofCompact.leftInverse (ε f - θ f.val))
      rw [h, add_sub_cancel_left, LinearMap.leftInverse_apply_of_inj
        (LinearMap.ker_eq_bot.mpr inj)]
  refine ⟨stable_domain hs B, real, fun y τ hτ f => fibre f y τ hτ, ?_⟩
  intro δ hδ
  rw [(hs (Epsilon.exceptional ordinaryShalikaLaws) A.coord).1] at hδ
  obtain ⟨⟨R, hR⟩, h⟩ := ev (chart M) A.coord.index A.coord.param
  obtain ⟨fin, hsum, _⟩ := (h R hR).2 δ hδ
  refine ⟨fin, fun f => ?_⟩
  exact (congrArg (fun u => u (ε f)) hsum.symm).trans (real.2.2.1 R hR f δ hδ)

end Langlands.Stabilization.Local.Twisted
