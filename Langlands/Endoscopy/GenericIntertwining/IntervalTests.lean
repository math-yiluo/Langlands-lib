import Langlands.Endoscopy.GenericIntertwining.CrossedFields

/-! # Specialization from comparisons on the interval of two chambers -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.CommonClosure Aubert.General ArthurNormalization
open ClassicalTits ClassicalWeight InversionProduct SignedPermutation ClassicalTable SameLeviFamily

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G]

theorem ChamberDistance.triangle {M : Subgroup G} {S : Set (LeviParabolic M)}
    {δ : LeviParabolic M → LeviParabolic M → ℕ} (g : ChamberDistance S δ)
    {P Q R : LeviParabolic M} (hp : P ∈ S) (hq : Q ∈ S) (hr : R ∈ S) :
    δ P R ≤ δ P Q + δ Q R := by
  generalize he : δ Q R = n
  induction n generalizing Q with
  | zero =>
    obtain rfl := g.eq_of_eq_zero Q hq R hr he
    simp
  | succ k ih =>
    obtain ⟨T, ht, hqt, htr⟩ := g.exists_adjacent Q hq R hr k he
    have h := ih ht htr
    rcases g.adjacent P hp Q hq T ht hqt with ha | ha <;> omega

namespace PairAssembly.WeylWeights

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G} {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {π : ℂ → Representation ℂ D.M V}
    {J : ∀ z, SameLeviFamily D.M (π z)} {s : ℂ}

/-- Prescribe a single functional at each chamber of the interval.
Outside the interval its value is immaterial. -/
structure IntervalTests (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z)) (s : ℂ)
    (u : ∀ z, Module.Dual ℂ (D.sections (π z)))
    (v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (π z))) where
  test : ∀ Q : LeviParabolic D.M, ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))
  source : test D.toLevi = u
  target : test w.pullback = v
  step : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    chamberDistance W.std D.M D.toLevi w.pullback =
      chamberDistance W.std D.M D.toLevi R + chamberDistance W.std D.M R w.pullback →
    ∃ U ∈ 𝓝 s, Q.CoefficientRelation R K π (fun z => J z Q R) (test Q) (test R)
      (W.scaledGamma Q R (W.edgeFields Q R)) U

namespace IntervalTests

variable {u : ∀ z, Module.Dual ℂ (D.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (π z))}

/-- The predecessor of an interval chamber on any shortest path from
the source is again in the interval. Track the field list by induction. -/
theorem pathTo (a : W.IntervalTests K π J s u v)
    (g : ChamberDistance (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M))
    {R : LeviParabolic D.M} (hr : R ∈ parabolicsWithLevi W.std D.M)
    (hi : chamberDistance W.std D.M D.toLevi w.pullback =
      chamberDistance W.std D.M D.toLevi R + chamberDistance W.std D.M R w.pullback) :
    ∃ b, W.GammaPath K π J s u R b (a.test R) ∧ b.Perm (W.fieldsOf (W.crossed R)) := by
  obtain ⟨hp, ht⟩ := framed_membership w W.source W.target
  generalize hn : chamberDistance W.std D.M D.toLevi R = n
  induction n generalizing R with
  | zero =>
    have he := g.eq_of_eq_zero _ hp R hr hn
    subst R
    rw [a.source, W.crossed_start]
    exact ⟨[], .nil, by simp [fieldsOf]⟩
  | succ k ih =>
    obtain ⟨Q, hq, hrq, hqp⟩ := g.exists_adjacent R hr _ hp k ((g.symm _ hr _ hp).trans hn)
    have hpq := (g.symm _ hp _ hq).trans hqp
    have hqr := (g.symm _ hq _ hr).trans hrq
    have hadd := hn.trans (congrArg (· + 1) hpq.symm)
    have hprev : chamberDistance W.std D.M D.toLevi w.pullback =
        chamberDistance W.std D.M D.toLevi Q + chamberDistance W.std D.M Q w.pullback := by
      have h₁ := g.triangle hp hq ht
      have h₂ := g.triangle hq hr ht
      omega
    obtain ⟨b, p, hb⟩ := ih hq hprev hpq
    obtain ⟨U, hu, he⟩ := a.step Q hq R hr hqr hadd hi
    exact ⟨b ++ W.edgeFields Q R, p.snoc hr hqr hadd hu he,
      (hb.append_right _).trans (W.fields_step g hq hr hqr hadd)⟩

theorem path (a : W.IntervalTests K π J s u v)
    (g : ChamberDistance (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M))
    (hL : W.L.Standard) :
    ∃ b, W.GammaPath K π J s u w.pullback b v ∧ b.Perm W.line.roots := by
  have ht := (framed_membership w W.source W.target).2
  rw [← a.target, ← W.fields_end hL]
  exact a.pathTo g ht (by rw [g.self_eq_zero _ ht, add_zero])

end IntervalTests

namespace ReflectedLine
variable [MeasurableSpace G] {σ : SignedPermutation m}
    {π₀ : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

theorem ordinary_of_interval (b : W.ReflectedLine K π₀ A q T B)
    (y : w.JacquetLine K (W.twists π₀ A q)) (hw : w.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hs : s ∈ y.S) (hL : W.L.Standard)
    (ch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (g : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (a : W.IntervalTests K (W.twists π₀ A q) T s (fun z => (y.Ω z).val) y.pulledTarget) :
    w.WhittakerEquation (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨_, path, fields⟩ := a.path g.distance hL
  exact b.ordinary_of_gammaPath y hw h hl he hs ch g path fields

theorem exceptional_of_interval {D' : Parabolic G} {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (b : W.ReflectedLine K π₀ A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π₀ A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hs : s ∈ y.S) (hL : W.L.Standard)
    (ch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (g : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (a : let hp := (framed_membership w₀ W.source W.target).1
         let hi := ((b.height _ hp).picture π₀ q W.twist).iwasawa
         let Y := ε.jacquetBack w₀ y hε hi
         W.IntervalTests K (W.twists π₀ A q) T s (fun z => (Y.Ω z).val) Y.pulledTarget) :
    w₀.ExceptionalEquation ε (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π₀ A q 0) (y.Ωw 0)) := by
  obtain ⟨_, path, fields⟩ := a.path g.distance hL
  exact b.exceptional_of_gammaPath y hε hw h hl he hs ch g path fields

end ReflectedLine
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
