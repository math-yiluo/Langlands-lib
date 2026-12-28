import Langlands.Stabilization.Ordinary.Spectral.PadicTempered
import Mathlib.Topology.Compactness.Lindelof

/-! Continuation of matching from the tempered axis and inversion on shifted height contours. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 240000

open Filter Finset MeasureTheory Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.WeightedCharacters Langlands.TraceFormula.Ordinary.WeightedFourier
open scoped Classical Topology CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe p q u v w r i b e z j d s

/-- Agreement on the real line determines both functions on any part of a contour up to a
null set, provided both are continuous at every value with non-null fibre. -/
theorem meromorphic_contour_on {V : Type*} [MeasurableSpace V] {ν : Measure V}
    (p : V → Prop) (x : V → ℂ) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hr : ∀ y : ℝ, f y = g y)
    (hatom : ∀ z, ν {v | p v ∧ x v = z} ≠ 0 → ContinuousAt f z ∧ ContinuousAt g z) :
    ∀ᵐ v ∂ν, p v → f (x v) = g (x v) := by
  have he := meromorphic_eq_of_real hf hg hr
  have hc : {z | f z = g z} ∈ codiscrete ℂ := by
    apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
    exact fun z => (he z).1
  have hd := mem_codiscrete'.mp hc
  have hs := hd.1.isClosed_compl.isLindelof.countable_of_isDiscrete hd.2
  have hn : ∀ᵐ v ∂ν, ∀ z ∈ {z | f z = g z}ᶜ, ¬ (p v ∧ x v = z) := by
    apply (ae_ball_iff hs).mpr
    intro z hz
    rw [ae_iff]
    simp only [not_not]
    by_contra h
    exact hz ((he z).2 (hatom z h).1 (hatom z h).2)
  filter_upwards [hn] with v hv
  intro hp
  by_contra h
  exact hv _ h ⟨hp,rfl⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {n : ℕ}
    {P : PadicCharacters.{p} M n} {J : Type q} (A : P.Rows J)

namespace PadicCharacters.Rows

/-- One complex line. Real arguments parametrize unitary twists, with both
sets of leading terms evaluated at a common inducing class. -/
structure Line (t : J) (I : Type w) [Fintype I] where
  source : Fin n → ℂ → ℂ
  target : I → ℂ → ℂ
  first : ∀ a, Meromorphic (source a)
  second : ∀ l, Meromorphic (target l)
  tempered : ∀ y : ℝ, ∃ (h : HeightImage M.α) (x : (sourceChart M).almost.Q),
    (∀ a, source a y = P.atHeight h x a) ∧ ∑ l, target l y = A.stableHeight t h x

namespace Line

variable {A} {t : J} {I : Type w} [Fintype I] (L : A.Line t I)

def original (z : ℂ) := ∑ a, A.delta t a * L.source a z

def changed (z : ℂ) := ∑ l, L.target l z

theorem real_eq (y : ℝ) : L.original y = L.changed y := by
  obtain ⟨h,x,hy,he⟩ := L.tempered y
  unfold changed original
  rw [he, ← A.transform_height, A.apply_transform]
  exact sum_congr rfl fun a _ => congrArg (A.delta t a * ·) (hy a)

theorem original_mero : Meromorphic L.original := by
  intro z
  exact MeromorphicAt.fun_sum fun a _ => (MeromorphicAt.const (A.delta t a) z).mul (L.first a z)

theorem changed_mero : Meromorphic L.changed := by
  intro z
  exact MeromorphicAt.fun_sum fun l _ => L.second l z

theorem continuation (z : ℂ) :
    L.original =ᶠ[𝓝[≠] z] L.changed ∧
      (ContinuousAt L.original z → ContinuousAt L.changed z → L.original z = L.changed z) :=
  meromorphic_eq_of_real L.original_mero L.changed_mero L.real_eq z

/-- Countably many lines may be used on different sets of parameters.
Only fibres of positive measure need regularity. -/
theorem ae_eq {V : Type*} [MeasurableSpace V] {ν : Measure V}
    (D : V → A.Line t I) (x : V → ℂ) (hc : (Set.range D).Countable)
    (h : ∀ L ∈ Set.range D, ∀ z, ν {v | D v = L ∧ x v = z} ≠ 0 →
      ContinuousAt L.original z ∧ ContinuousAt L.changed z) :
    ∀ᵐ v ∂ν, (D v).original (x v) = (D v).changed (x v) := by
  have hr : ∀ᵐ v ∂ν, ∀ L ∈ Set.range D, D v = L → L.original (x v) = L.changed (x v) := by
    apply (ae_ball_iff hc).mpr
    intro L hL
    exact meromorphic_contour_on (fun v => D v = L) x L.original_mero L.changed_mero L.real_eq
      (h L hL)
  filter_upwards [hr] with v hv
  exact hv _ (Set.mem_range_self v) rfl

end Line

section Shifts

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [MeasurableSpace E] [Module ℝ E]
    (ht : rationalPoints M.G →* Multiplicative E) (Z : Subgroup (rationalPoints M.G))
    [MeasurableSpace (Axis ht Z)] (dξ : Measure (Axis ht Z))
    {C : Type} [Fintype C] (vol : Measure E) (ball : Set E) (chamber : C → Set E)
    (ε : C → E →ₗ[ℝ] ℝ) (X : Heights ht)

omit [CharZero F] in
private theorem sum_shifted {I : Type*} [Fintype I] (b : I → ℂ)
    (f : I → C → Axis ht Z → ℂ)
    (hi : ∀ a k, Integrable (fun ξ => f a k ξ * phase ht Z X ξ) dξ) :
    ∑ a, b a * shifted ht Z dξ vol ball chamber ε X (f a) =
      shifted ht Z dξ vol ball chamber ε X (fun k ξ => ∑ a, b a * f a k ξ) := by
  unfold shifted coefficient
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [sum_mul, mul_assoc (b _) _ (phase _ _ _ _)]
  rw [integral_finsetSum _ (fun a _ => (hi a k).const_mul (b a))]
  simp_rw [integral_const_mul, sum_mul, mul_sum]
  exact sum_congr rfl fun a _ => by ring

variable {A} {t : J} {I : Type w} [Fintype I]

/-- A shifted height calculation, with the line allowed to vary along
each chamber contour. -/
structure Contour (A : P.Rows J) (t : J) (I : Type w) [Fintype I] where
  line : C → Axis ht Z → A.Line t I
  arg : C → Axis ht Z → ℂ
  source_integrable : ∀ a k, Integrable (fun ξ =>
    (line k ξ).source a (arg k ξ) * phase ht Z X ξ) dξ
  target_integrable : ∀ l k, Integrable (fun ξ =>
    (line k ξ).target l (arg k ξ) * phase ht Z X ξ) dξ

namespace Contour

variable {ht Z dξ X} (D : Contour (C := C) ht Z dξ X A t I)

def Regular : Prop := ∀ k, ∀ᵐ ξ ∂dξ,
  ContinuousAt (D.line k ξ).original (D.arg k ξ) ∧ ContinuousAt (D.line k ξ).changed (D.arg k ξ)

def Equal : Prop := ∀ k, ∀ᵐ ξ ∂dξ,
  (D.line k ξ).original (D.arg k ξ) = (D.line k ξ).changed (D.arg k ξ)

omit [MeasurableSpace E] [Module ℝ E] [Fintype C] in
theorem of_regular (hr : D.Regular) : D.Equal := by
  intro k
  filter_upwards [hr k] with ξ h
  exact ((D.line k ξ).continuation _).2 h.1 h.2

omit [MeasurableSpace E] [Module ℝ E] [Fintype C] in
theorem of_fibres (hc : ∀ k, (Set.range (D.line k)).Countable)
    (ha : ∀ k, ∀ L ∈ Set.range (D.line k), ∀ z, dξ {ξ | D.line k ξ = L ∧ D.arg k ξ = z} ≠ 0 →
      ContinuousAt L.original z ∧ ContinuousAt L.changed z) : D.Equal :=
  fun k => Line.ae_eq (D.line k) (D.arg k) (hc k) (ha k)

def source (a : Fin n) := shifted ht Z dξ vol ball chamber ε X
  (fun k ξ => (D.line k ξ).source a (D.arg k ξ))

def target (l : I) := shifted ht Z dξ vol ball chamber ε X
  (fun k ξ => (D.line k ξ).target l (D.arg k ξ))

theorem shifted_eq (he : D.Equal) :
    A.transform t (D.source vol ball chamber ε) = ∑ l, D.target vol ball chamber ε l := by
  rw [A.apply_transform]
  unfold source target
  have hs := sum_shifted ht Z dξ vol ball chamber ε X (A.delta t)
    (fun a k ξ => (D.line k ξ).source a (D.arg k ξ)) D.source_integrable
  have ht' := sum_shifted ht Z dξ vol ball chamber ε X (fun _ : I => (1 : ℂ))
    (fun l k ξ => (D.line k ξ).target l (D.arg k ξ)) D.target_integrable
  simp only [one_mul] at ht'
  rw [hs, ht']
  unfold shifted coefficient
  refine sum_congr rfl fun k _ => congrArg (_ * ·) (congrArg (· * _) (integral_congr_ae ?_))
  filter_upwards [he k] with ξ hξ
  exact congrArg (· * phase ht Z X ξ) hξ

end Contour

/-- Construct the change of weighted tests from tempered matches on lines.
The two shifted expansions are required separately, before invariantization. -/
def change_of_shifts (U : PadicBlock.{u,v,s} n) (K : PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)
    (tests : ∀ g l, (U.B g).Test →ₗ[ℂ] (K.H.B l).Test)
    (classes : ∀ g l, (U.B g).Q →ₗ[ℂ] (K.H.B l).Q)
    (commutes : U.C.MatrixChange K.H.D.ordinary classes tests)
    (hd : (A.datum t).pair.rows.Determines)
    (data : ∀ g, (U.B g).Test → Contour (C := C) ht Z dξ X A t K.H.Λ)
    (good : ∀ g f, (data g f).Regular ∨
      ((∀ k, (Set.range ((data g f).line k)).Countable) ∧
       ∀ k, ∀ L ∈ Set.range ((data g f).line k), ∀ z,
         dξ {ξ | (data g f).line k ξ = L ∧ (data g f).arg k ξ = z} ≠ 0 →
           ContinuousAt L.original z ∧ ContinuousAt L.changed z))
    (ordinary : ∀ g f, U.weighted g f = (data g f).source vol ball chamber ε)
    (other : ∀ g f l, K.J l (tests g l f) = (data g f).target vol ball chamber ε l) :
    PadicBlock.Change A U t K where
  tests := tests
  classes := classes
  commutes := commutes
  determines := hd
  matching g f := by
    have he : (data g f).Equal := by
      rcases good g f with h | ⟨hc,ha⟩
      · exact (data g f).of_regular h
      · exact (data g f).of_fibres hc ha
    apply (A.matches_iff t hd _ _).mpr
    rw [ordinary, (data g f).shifted_eq vol ball chamber ε he]
    exact sum_congr rfl fun l _ => (other g f l).symm

end Shifts
end PadicCharacters.Rows
end Langlands.Stabilization.Ordinary.Spectral
