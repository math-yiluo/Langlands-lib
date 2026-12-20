import Langlands.Endoscopy.GenericIntertwining.PairAssembly

/-! # Comparison on a chamber and specialization of the classical equations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u v w₁ w₂

/-- Compare gamma functions at the actual input of a grade of weight `a.weight`.
The point `t` is the parameter before multiplication by the weight. -/
def ShahidiGrade.Agrees (t : ℂ) (a b : ShahidiGrade) : Prop :=
  a.weight = b.weight ∧ a.gamma =ᶠ[𝓝[≠] ((a.weight : ℂ) * t)] b.gamma

theorem ShahidiGrade.Agrees.eval {a b : ShahidiGrade} {s c : ℂ}
    (h : Agrees (c * s) a b) (hc : c ≠ 0) :
    ∀ᶠ z in 𝓝[≠] s, a.eval (c * z) = b.eval (c * z) := by
  have ha : (a.weight : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.positive.ne'
  have ht : Tendsto (fun z : ℂ => (a.weight : ℂ) * (c * z)) (𝓝[≠] s)
      (𝓝[≠] ((a.weight : ℂ) * (c * s))) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h' : Continuous (fun z : ℂ => (a.weight : ℂ) * (c * z)) := by fun_prop
      exact (h'.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun he => hz (mul_left_cancel₀ hc (mul_left_cancel₀ ha he))
  filter_upwards [ht.eventually h.2] with z hz
  unfold ShahidiGrade.eval
  rwa [← h.1]

theorem ShahidiGrade.agrees_list {a b : List ShahidiGrade} {s c : ℂ}
    (h : List.Forall₂ (Agrees (c * s)) a b) (hc : c ≠ 0) :
    ∀ᶠ z in 𝓝[≠] s, a.map (fun g => g.eval (c * z)) = b.map (fun g => g.eval (c * z)) := by
  induction h with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons hab _ ih =>
    filter_upwards [hab.eval hc, ih] with z he ht
    rw [List.map_cons, List.map_cons, he, ht]

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {σ : SignedPermutation m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {g : Root m → List ShahidiGrade} {s : ℂ}

theorem slope_ne (d : Direction m) (r : Root m) : slope d r ≠ 0 := by
  rcases r with ⟨p, b⟩ | i
  · exact d.slope_ne p b
  · exact d.ne i

/-- The local comparison is required only for the roots in the chosen reduction. -/
def MatchesGrades (x : PairAssembly.{u,v} F E m) (d : Direction m) (l : List (Root m))
    (g : Root m → List ShahidiGrade) (s : ℂ) : Prop :=
  ∀ r ∈ l, List.Forall₂ (ShahidiGrade.Agrees (slope d r * s)) (g r) (x.grades r)

theorem MatchesGrades.coefficients (h : x.MatchesGrades d l g s) :
    x.coefficients d g l =ᶠ[𝓝[≠] s] x.factors.table.coefficients d l := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons r l ih =>
    have ht : x.MatchesGrades d l g s := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hh := ShahidiGrade.agrees_list (h r List.mem_cons_self) (slope_ne d r)
    filter_upwards [hh, ih ht] with z hz he
    change (x.line d r).shahidi x.lam (g r) (slope d r) z :: x.coefficients d g l z =
      (x.factors.table.step d r).coefficient z :: x.factors.table.coefficients d l z
    rw [he, ← x.shahidi_eq d r z]
    unfold ArthurLine.shahidi
    rw [hz]

variable {G : Type w₁} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type w₂} [AddCommGroup V] [Module ℂ V] {D P Q : Parabolic G}
    {π : ℂ → Representation ℂ D.M V}

/-- Specialize the ordinary comparison after a grade-by-grade comparison
in the convergence chamber, allowing poles at the specialization point. -/
theorem whittaker {w : Lift D P}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z)))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : ∀ᶠ z in 𝓝[≠] s, w.HasReduction (π z) (J z) (y.Ω z) (y.Ωw z)
      (x.coefficients d g l z))
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) := by
  refine (x.reduction d hA).whittaker h.stable hl he y hs ?_ hn
  filter_upwards [hg.coefficients, hr] with z hz hred
  rwa [← hz]

/-- Apply the same chamber argument to the residual lift. The normalization
on the original parameter is compared separately before translation. -/
theorem exceptional (ε : Conjugator D Q) (w : Lift D D) (π : ℂ → Representation ℂ D.M V)
    {J R : ∀ z, (Q.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ y.K) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : ∀ᶠ z in 𝓝[≠] s, (ε.residual w).HasReduction (ε.toLift.act (π z)) (J z)
      (y.Ω z) (y.Ωw z) (x.coefficients d g l z))
    {B : ArthurLine (InversionField F E)} (hb : B.roots.Perm A.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : Q.sections (ε.toLift.act (π z)),
      R z f = (B.scalar x.lam z)⁻¹ • J z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (y.Ω 0)
      (ε.target w (π 0) (y.Ωw 0)) := by
  refine (x.reduction d hA).exceptional ε w π h.stable hl he y hε hs ?_ hb h₀ h₁ h₂ hn
  filter_upwards [hg.coefficients, hr] with z hz hred
  rwa [← hz]

end PairAssembly

end Langlands.Endoscopy.GenericIntertwining
