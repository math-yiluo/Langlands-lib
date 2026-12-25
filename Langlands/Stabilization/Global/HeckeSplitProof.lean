import Langlands.Stabilization.Global.HeckeSplit
import Langlands.Analysis.OperatorTraceProof

/-! # Main and proper traces in the comparison: proof -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe u v w r i

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (s : Label F G hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))
  {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (B : Datum hG A)

/-- The main operator depends on the test only through the test function. -/
theorem mainOp_test_congr {f₁ f₂ : AdelicGroupPoints F G → ℂ} (h : f₁ = f₂)
    (hf₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F G))) (p : A) :
    mainOp s L V B hf₁ p = mainOp s L V B hf₂ p := by
  subst h
  rfl

variable {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)

/-- The virtual operator depends on the test only through the test function. -/
theorem piDisc_test_congr {f₁ f₂ : AdelicGroupPoints F G → ℂ} (h : f₁ = f₂)
    (hf₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F G))) (p : A) :
    piDisc s L V B P hf₁ p = piDisc s L V B P hf₂ p := by
  subst h
  rfl

/-- The trace of a proper component depends on the test only through the test function. -/
theorem trace_proper_test_congr {f₁ f₂ : AdelicGroupPoints F G → ℂ} (h : f₁ = f₂)
    (hf₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F G))) (p : A)
    (j : Σ l, RegularClass (levi l)) :
    operatorTrace ((piDisc s L V B P hf₁ p).proper j) =
      operatorTrace ((piDisc s L V B P hf₂ p).proper j) := by
  subst h
  rfl

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))] [MeasurableSpace A] [BorelSpace A]

/-- The height coefficient depends on the test only through the test function. -/
theorem coefficient_test_congr {f₁ f₂ : AdelicGroupPoints F G → ℂ} (h : f₁ = f₂)
    (hf₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F G))) (x : A) :
    coefficient s L V B P hf₁ x = coefficient s L V B P hf₂ x := by
  subst h
  rfl

/-- The fixed-radius distribution depends on the test only through the test function. -/
theorem atRadius_test_congr {f₁ f₂ : AdelicGroupPoints F G → ℂ} (h : f₁ = f₂)
    (hf₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hf₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F G)))
    (labels : Set (Label F G hsmooth)) (radius : CanonicalInfinitesimalCharacter F G hsmooth → ℝ)
    (t : ℝ) : atRadius L V B P hf₁ labels radius t = atRadius L V B P hf₂ labels radius t := by
  subst h
  rfl

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

/-- Every operator on a zero Hilbert space has trace zero. -/
theorem operatorTrace_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Subsingleton E] (T : E →L[ℂ] E) :
    operatorTrace T = 0 := by
  have hT : T = 0 := by
    ext x
    exact Subsingleton.elim _ _
  rw [hT]
  exact operatorTrace_zero

/-- The closed span of an empty selection is the zero subspace. -/
theorem selectedSpan_eq_bot_of_eq_empty {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ G E}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {T : Set (isotypicParts ρ hρ)} (hT : T = ∅) :
    selectedSpan T = ⊥ := by
  subst hT
  rw [selectedSpan, iSup_of_empty]
  exact IsClosed.submodule_topologicalClosure_eq (by
    rw [Submodule.bot_coe]
    exact isClosed_singleton)

/-- An operator on the closed span of an empty selection has trace zero. -/
theorem operatorTrace_selectedSpan_of_eq_empty {G : Type*} [Group G] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ G E}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {T : Set (isotypicParts ρ hρ)} (hT : T = ∅)
    (O : selectedSpan T →L[ℂ] selectedSpan T) : operatorTrace O = 0 := by
  have : Subsingleton (selectedSpan T) := by
    rw [selectedSpan_eq_bot_of_eq_empty hT]
    infer_instance
  exact operatorTrace_eq_zero_of_subsingleton O

/-- A test at level `S` and its inclusion into the Hecke module are the same function. -/
theorem includeLevel_val {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S : Finset (FinitePlace F)} (f : X.Level S) : (includeLevel f).val = f.val :=
  rfl

namespace HeckeLevi

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {κ : Type w}

/-- Integrability of a test at level `S`, as a function. -/
theorem levelTest (H : HeckeLevi X A κ) {S : Finset (FinitePlace F)} (f : X.Level S) :
    Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F X.G)) :=
  H.test (includeLevel f)

variable [MeasurableSpace A] [BorelSpace A]

theorem main_eq (H : HeckeLevi X A κ) {S : Finset (FinitePlace F)} (J : HeckeJoint X S)
    (f : X.Level S) (a : J.pairs) :
    H.main J f a = ∫ p, operatorTrace (mainOp (J.label a) X.U.K S H.B (H.levelTest f) p) := by
  unfold HeckeLevi.main
  exact congrArg (integral _) (funext fun p => congrArg operatorTrace
    (mainOp_test_congr (J.label a) X.U.K S H.B (includeLevel_val f) _ _ p))

set_option maxHeartbeats 1000000 in
theorem proper_eq (H : HeckeLevi X A κ) {S : Finset (FinitePlace F)} (J : HeckeJoint X S)
    (f : X.Level S) (j : H.family.Pair) (a : J.pairs) :
    H.proper J f j a = ∫ p, operatorTrace ((piDisc (J.label a) X.U.K S H.B (H.terms S)
      (H.levelTest f) p).proper j) := by
  unfold HeckeLevi.proper
  exact congrArg (integral _) (funext fun p =>
    trace_proper_test_congr (J.label a) X.U.K S H.B (H.terms S) (includeLevel_val f) _ _ p j)

theorem joint_eq (H : HeckeLevi X A κ) [Fintype κ]
    [∀ l, Fintype (RegularClass (H.family.levi l))] {S : Finset (FinitePlace F)}
    (J : HeckeJoint X S) (f : X.Level S) (a : J.pairs) :
    H.joint J f a = coefficient (J.label a) X.U.K S H.B (H.terms S) (H.levelTest f) 0 := by
  unfold HeckeLevi.joint
  exact coefficient_test_congr _ _ _ _ _ (includeLevel_val f) _ _ 0

/-- Under an empty proper selection every proper trace vanishes. -/
theorem proper_eq_zero (H : HeckeLevi X A κ) {S : Finset (FinitePlace F)} (J : HeckeJoint X S)
    (f : X.Level S) (j : H.family.Pair) (a : J.pairs)
    (ha : (selected (J.label a) X.U.K S H.B (H.terms S)).selected j.1 = ∅) :
    H.proper J f j a = 0 := by
  have h0 : ∀ p : A, operatorTrace ((piDisc (J.label a) X.U.K S H.B (H.terms S)
      (H.test (includeLevel f)) p).proper j) = 0 :=
    fun p => operatorTrace_selectedSpan_of_eq_empty ha _
  simp only [HeckeLevi.proper, h0, integral_zero]

/-- Under empty proper selections on `T` the proper contribution vanishes. -/
theorem remainder_eq_zero (H : HeckeLevi X A κ) [Fintype κ]
    [∀ l, Fintype (RegularClass (H.family.levi l))] {S : Finset (FinitePlace F)}
    (J : HeckeJoint X S) (T : Set J.pairs) (hT : H.EmptyProper J T) (f : X.Level S) :
    H.remainder J T f = 0 := by
  have h0 : ∀ (j : H.family.Pair) (a : T), H.proper J f j a.val = 0 :=
    fun j a => H.proper_eq_zero J f j a.val (hT a.val a.property j)
  simp only [HeckeLevi.remainder, h0, tsum_zero, mul_zero, Finset.sum_const_zero]

end HeckeLevi

/-- `HeckeSplitStatement`: the main and proper traces in the comparison at a
Hecke class. -/
theorem heckeSplit : HeckeSplitStatement.{u, w, r, i} := by
  intro hFR hJoint hOrd hLev hDisc F _ _ X _ _ A _ _ _ _ _ κ H _ _ S J t I R C hAt hExpAt hExp
    Q q c T
  have hmb : ∀ f : X.Level S, AbsoluteTraces (fun (a : J.labels) p =>
      operatorTrace (mainOp a.val X.U.K S H.B (H.levelTest f) p)) := fun f => by
    have e : (fun (a : J.labels) p =>
        operatorTrace (mainOp a.val X.U.K S H.B (H.test (includeLevel f)) p)) =
        fun (a : J.labels) p => operatorTrace (mainOp a.val X.U.K S H.B (H.levelTest f) p) :=
      funext fun a => funext fun p => congrArg operatorTrace
        (mainOp_test_congr a.val X.U.K S H.B (includeLevel_val f) _ _ p)
    have hb := hAt.mainBound f
    rw [e] at hb
    exact hb
  have hpb : ∀ (f : X.Level S) j, AbsoluteTraces (fun (a : J.labels) p =>
      operatorTrace ((piDisc a.val X.U.K S H.B (H.terms S) (H.levelTest f) p).proper j)) :=
    fun f j => by
      have e : (fun (a : J.labels) p => operatorTrace
          ((piDisc a.val X.U.K S H.B (H.terms S) (H.test (includeLevel f)) p).proper j)) =
          fun (a : J.labels) p => operatorTrace
            ((piDisc a.val X.U.K S H.B (H.terms S) (H.levelTest f) p).proper j) :=
        funext fun a => funext fun p =>
          trace_proper_test_congr a.val X.U.K S H.B (H.terms S) (includeLevel_val f) _ _ p j
      have hb := hAt.properBound f j
      rw [e] at hb
      exact hb
  have htr : ∀ f : X.Level S, I (includeLevel f) =
      atRadius X.U.K S H.B (H.terms S) (H.levelTest f) J.labels J.norms.imaginarySize t :=
    fun f => (hAt.trace f).trans (atRadius_test_congr X.U.K S H.B (H.terms S)
      (includeLevel_val f) _ _ J.labels J.norms.imaginarySize t)
  have heig : ∀ (f g : X.Level S) (h : X.U.SphericalTest S), g.val = convolve h f.val →
      ∀ a : J.pairs, J.radius a = t →
        coefficient (J.label a) X.U.K S H.B (H.terms S) (H.levelTest g) 0 =
          transform h (J.family a).val *
            coefficient (J.label a) X.U.K S H.B (H.terms S) (H.levelTest f) 0 :=
    fun f g h hg a ha => by
      have e := hAt.eigen f g h hg a ha
      rw [H.joint_eq J g a, H.joint_eq J f a] at e
      exact e
  have hfin : ∀ f : X.Level S, (J.family '' {a | J.radius a = t ∧
      coefficient (J.label a) X.U.K S H.B (H.terms S) (H.levelTest f) 0 ≠ 0}).Finite :=
    fun f => by
      have e := hAt.finite f
      simp only [HeckeLevi.joint_eq] at e
      exact e
  have hj := hJoint hFR X S J (B := H.B) (P := H.terms S) H.central H.theta hAt.omega
    H.levelTest t I R C hExpAt hExp hmb hpb htr heig hfin
  have hComp : H.Comparison J q t c C (fun f => ∑' a : T, H.main J f a.val) := by
    intro f
    obtain ⟨hsum, hmain, hproper, heq⟩ := (hj f).2 q c
    have hmain' : Summable (fun a : T => ‖H.main J f a.val‖) := by
      simp only [HeckeLevi.main_eq]
      exact hmain
    have hsplit : X.component q C c (includeLevel f) =
        (∑' a : T, H.main J f a.val) + H.remainder J T f := by
      simp only [HeckeLevi.remainder, HeckeLevi.main_eq, HeckeLevi.proper_eq]
      exact heq
    refine ⟨?_, hmain', ?_, (Summable.of_norm hmain').hasSum,
      fun hE => H.remainder_eq_zero J T hE f, hsplit, ?_⟩
    · simp only [HeckeLevi.joint_eq]
      exact hsum
    · simp only [HeckeLevi.proper_eq]
      exact hproper
    intro E B C' hCI g hg
    rw [← hsplit]
    have hc := DFunLike.congr_fun (hCI S J.good f g hg) c
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
    exact hc
  refine ⟨hComp, ?_⟩
  intro _ hO D hDJ hCov hTC
  obtain ⟨hg, hgJ⟩ : ∃ h : X.V ⊆ S, D.level S h = J := ⟨J.good, hDJ⟩
  subst hgJ
  obtain ⟨hv, hθ, hω, ha, hξ, hθa, hU⟩ := hO
  obtain ⟨⟨R0, hR0, hR0u⟩, hiff⟩ := hDisc hLev X D q t c hCov hTC
  have hAtL := (hiff R0).1 hR0
  have hval : ∀ f : X.Level S,
      ∑' a : T, H.main (D.level S hg) f a.val = R0 (includeLevel f) := by
    intro f
    obtain ⟨-, htr, -⟩ := hAtL S hg f
    have hm := (hOrd X S (D.level S hg) H.B hv H.central D.ordinary (D.omega S hg) hθ hω ha hξ
      hθa hU f (H.levelTest f)).1
    have hfun : (fun a : T => H.main (D.level S hg) f a.val) =
        fun a : T => operatorTrace ((D.level S hg).ordinaryOp D.reductive f
          (D.test (includeLevel f)) a.val) :=
      funext fun a => (H.main_eq _ f a.val).trans (hm a.val)
    rw [hfun]
    exact htr.tsum_eq
  have hM : (fun f : X.Level S => R0 (includeLevel f)) =
      fun f => ∑' a : T, H.main (D.level S hg) f a.val :=
    funext fun f => (hval f).symm
  refine ⟨R0, ⟨hR0, hAtL, ?_⟩, ?_⟩
  · rw [hM]
    exact hComp
  · rintro M ⟨hM', -, -⟩
    exact hR0u M hM'

end Langlands.Stabilization.Global
