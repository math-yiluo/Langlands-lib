import Langlands.Endoscopy.CoTempered.CompactCharts
import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Compact tests on flat families of normalized induced sections -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open GenericIntertwining
universe g r t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  {S : Type t} (Y : Series.{g,r,t} S K)

/-- Restriction to the compact subgroup with values in the untwisted carrier. -/
def restrict (s : S) : (Y.induced s).Sec →ₗ[ℂ] (K → Y.A) where
  toFun f k := f.1.1 k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_injective (s : S) : Function.Injective (Y.restrict s) := by
  intro f g h
  apply (Y.picture s).toLinearEquiv.injective
  apply Subtype.ext
  apply Subtype.ext
  funext k
  exact congrFun h k

theorem restrict_chart (s t : S) (f : (Y.induced s).Sec) :
    Y.restrict t (Y.chart s t f) = Y.restrict s f :=
  funext (Y.chart_eval s t f)

/-- An algebraic left inverse of restriction. Its values off the restriction
range are irrelevant for testing sections. -/
def retract (s : S) : (K → Y.A) →ₗ[ℂ] (Y.induced s).Sec := (Y.restrict s).leftInverse

theorem retract_restrict (s : S) (f : (Y.induced s).Sec) :
    Y.retract s (Y.restrict s f) = f :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (Y.restrict_injective s)) f

/-- Extend a coefficient test in one fiber to a test of compact restrictions
in every fiber. -/
def extendDual (s : S) (l : Module.Dual ℂ (Y.induced s).Sec) : Module.Dual ℂ (K → Y.A) :=
  l.comp (Y.retract s)

theorem extendDual_restrict (s t : S) (l : Module.Dual ℂ (Y.induced t).Sec)
    (f : (Y.induced s).Sec) :
    Y.extendDual t l (Y.restrict s f) = l (Y.chart s t f) := by
  rw [← Y.restrict_chart s t f, extendDual, LinearMap.comp_apply, Y.retract_restrict]

variable (A B : Series.{g,r,0} ℂ K)

abbrev family (s : ℂ) : Representation ℂ A.D.M A.A := (A.twisted s).representation

theorem flat_chart (z : ℂ) (v : (A.induced z).Sec) :
    Flat A.D K.toSubgroup A.family (fun s => A.chart z s v) := by
  intro s k hk
  exact (A.chart_eval z s v ⟨k, hk⟩).trans (A.chart_eval z 0 v ⟨k, hk⟩).symm

theorem eq_chart (f : ∀ s, (A.induced s).Sec) (hf : Flat A.D K.toSubgroup A.family f)
    (z s : ℂ) : f s = A.chart z s (f z) := by
  apply A.restrict_injective s
  rw [A.restrict_chart]
  funext k
  exact (hf s k k.property).trans (hf z k k.property).symm

theorem exists_flat (z : ℂ) (v : (A.induced z).Sec) :
    ∃ f, Flat A.D K.toSubgroup A.family f ∧ f z = v :=
  ⟨_, A.flat_chart z v, A.chart_self z v⟩

/-- The compact tests used for regularity of the reflection are equivalent
to the coefficient tests in the charts of the diagram. -/
theorem holomorphic_iff (T : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) :
    Charts.Holomorphic A.induced B.induced (A.chart 0) (B.chart 0) T ↔
    ∀ f, Flat A.D K.toSubgroup A.family f → ∀ l : Module.Dual ℂ (K → B.A),
      AnalyticAt ℂ (fun s => l (B.restrict s (T s (f s)))) 0 := by
  constructor
  · intro h f hf l
    have he (s : ℂ) : B.restrict s (T s (f s)) =
        B.restrict 0 (B.chart s 0 (T s (A.chart 0 s (f 0)))) := by
      rw [B.restrict_chart, A.eq_chart f hf 0 s]
    simp_rw [he]
    exact h (f 0) (l.comp (B.restrict 0))
  · intro h f l
    have ht := h _ (A.flat_chart 0 f) (B.extendDual 0 l)
    simp_rw [B.extendDual_restrict] at ht
    exact ht

end Langlands.Endoscopy.CoTempered.MainDiagram.Series
