import Langlands.Endoscopy.Weighted.MatchingParameters
import Langlands.Endoscopy.Weighted.FacetComparison

/-! # Stable subtraction and transfer of the standard weighted identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard
open scoped NNReal

universe v w i j l a b d t

variable {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {D : BasedDatum} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {α : Type*} {ι : Type*} {N : ℕ}

theorem StableTower.stable_zero (T : StableTower α) (J : α → ℂ) (h : ∀ i, J i = 0)
    (i : α) : T.stable J i = 0 := by
  rw [T.stable_eq, h, Finset.sum_eq_zero, sub_zero]
  intro s _
  rw [T.stable_zero J h (T.child i s), mul_zero]
termination_by T.dim i
decreasing_by exact T.decrease i s

/-- A choice of rational orbit representatives, lattice, weights of parabolics
and measures at every rational regular parameter. -/
structure LieUnitFamily (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I) where
  data : RegularParameter π ρ S → LieSumData.{_,v,w,i,j,l} F
  measures : ∀ b, (data b).Measures

namespace LieUnitFamily

variable (U : LieUnitFamily π ρ S)

def value (b : RegularParameter π ρ S) (w : (U.data b).C → ℂ) : ℂ :=
  (U.data b).value (U.measures b) w

/-- A geometric support test, before integration or summation. -/
def Supported : Prop :=
  ∀ b c (g : (U.data b).G), g • (U.data b).point c ∈ (U.data b).U → b.Integral

theorem value_eq_zero (h : U.Supported) {b : RegularParameter π ρ S} (hb : ¬b.Integral)
    (w : (U.data b).C → ℂ) : U.value b w = 0 :=
  LieSumData.value_eq_zero _ _ fun c g he => hb (h b c g he)

/-- Ordinary-class comparison for two specified character functions. -/
def Compared (V : LieUnitFamily π' ρ S) (q : ℕ) (b : RegularParameter π ρ S)
    (c : RegularParameter π' ρ S) (w : (U.data b).C → ℂ) (v : (V.data c).C → ℂ) : Prop :=
  ∃ (e : (U.data b).C ≃ (V.data c).C) (count dim : ℕ) (h : (U.data b).C → ℝ≥0),
    (U.data b).FacetComparison (U.measures b) (V.data c) (V.measures c) e q count dim h ∧
    ∀ a, w a = v (e a)

theorem Compared.value_eq {U : LieUnitFamily π ρ S} {V : LieUnitFamily π' ρ S}
    {q : ℕ} {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    {w : (U.data b).C → ℂ} {v : (V.data c).C → ℂ}
    (h : U.Compared V q b c w v) : U.value b w = V.value c v := by
  obtain ⟨_, _, _, _, he, hw⟩ := h
  exact he.value_eq hw

end LieUnitFamily

/-- The common root and index data used by the standard identity. `S` is the
endoscopic Levi subsystem viewed in `D`, `M` the ordinary Levi. Each node of
the stable tower receives a restriction from the initial regular parameter. -/
structure StandardDiagram (ρ σ : Γ →* D.datum.Aut) (S M : Set D.I) (α : Type*) (ι : Type*) where
  H : α → BasedDatum.{a,b,d}
  η : ∀ i, Γ →* (H i).datum.Aut
  T : ∀ i, Set (H i).I
  restrict : ∀ i, ParameterRestriction ρ (η i) S (T i)
  tower : StableTower.{_,t} α
  node : ι → α
  leviIndex : ℕ
  ambientIndex : ι → ℕ
  levi_ne : leviIndex ≠ 0
  ambient_ne : ∀ s, ambientIndex s ≠ 0

namespace StandardDiagram

variable {A : StandardDiagram ρ σ S M α ι}

/-- The input to stable subtraction over a single local field. The character
can depend on the original endoscopic parameter. -/
structure Realization (A : StandardDiagram ρ σ S M α ι) (π : UnramifiedQuotient F Γ) where
  image : RegularParameter π ρ S → RegularParameter π σ M
  projects : IsParameterProjection image
  ordinary : LieUnitFamily.{v,w,i,j,l,_,_,_,_,_} π σ M
  character : ∀ b, (ordinary.data (image b)).C → ℂ
  induced : ∀ s, LieUnitFamily.{v,w,i,j,l,_,_,_,_,_} π (A.η s) (A.T s)

namespace Realization

variable (X : A.Realization π)

def weighted (b : RegularParameter π ρ S) : ℂ :=
  X.ordinary.value (X.image b) (X.character b)

def trivial (b : RegularParameter π ρ S) (i : α) : ℂ :=
  (X.induced i).value ((A.restrict i).map b) (fun _ => 1)

def stable (b : RegularParameter π ρ S) (i : α) : ℂ :=
  A.tower.stable (X.trivial b) i

theorem stable_eq (b : RegularParameter π ρ S) (i : α) :
    X.stable b i = X.trivial b i -
      ∑ s : A.tower.proper i, (A.tower.index i s : ℂ)⁻¹ * X.stable b (A.tower.child i s) :=
  A.tower.stable_eq _ _

def Supported : Prop :=
  X.ordinary.Supported ∧ ∀ i, (X.induced i).Supported

variable [Fintype ι]

/-- The standard identity at one regular parameter. -/
def Equation (b : RegularParameter π ρ S) : Prop :=
  X.weighted b = (A.leviIndex : ℂ) *
    ∑ s : ι, (A.ambientIndex s : ℂ)⁻¹ * X.stable b (A.node s)

theorem equation_of_not_integral (hs : X.Supported) {b : RegularParameter π ρ S}
    (hb : ¬b.Integral) : X.Equation b := by
  have hw : X.weighted b = 0 :=
    X.ordinary.value_eq_zero hs.1 (mt (X.projects.integral_iff b).mp hb) _
  have hj : ∀ i, X.trivial b i = 0 := fun i =>
    (X.induced i).value_eq_zero (hs.2 i) (mt ((A.restrict i).integral_iff b).mp hb) _
  have hz : ∀ i, X.stable b i = 0 := A.tower.stable_zero _ hj
  simp [Equation, hw, hz]

theorem all_iff_integral (hs : X.Supported) :
    (∀ b, X.Equation b) ↔ ∀ b : IntegralRegularParameter π ρ S, X.Equation b.val := by
  refine ⟨fun h b => h b.val, fun h b => ?_⟩
  by_cases hb : b.Integral
  · exact h ⟨b, hb⟩
  · exact X.equation_of_not_integral hs hb

end Realization

variable (A) (P : LabelField π₀ π) (Q : LabelField π₀ π')

/-- Labelling inputs on the initial quotient, the ordinary quotient and
every induced group. -/
def Labellings : Prop :=
  RegularLabellingStatement P.grading π π₀ ρ S ∧
  RegularLabellingStatement P.grading π π₀ σ M ∧
  ∀ i, RegularLabellingStatement P.grading π π₀ (A.η i) (A.T i)

/-- Only the comparisons on the integral locus are needed. Neither line
contains stable subtraction. -/
def OrdinaryComparison (X : A.Realization π) (Y : A.Realization π') : Prop :=
  (∀ b c, RegularParameter.Matches P Q b c → b.Integral → c.Integral →
    RegularParameter.Matches P Q (X.image b) (Y.image c) →
    X.ordinary.Compared Y.ordinary (Nat.card k) (X.image b) (Y.image c)
      (X.character b) (Y.character c)) ∧
  ∀ i b c, RegularParameter.Matches P Q b c → b.Integral → c.Integral →
    (X.induced i).Compared (Y.induced i) (Nat.card k) b c (fun _ => 1) (fun _ => 1)

variable {A P Q} {X : A.Realization π} {Y : A.Realization π'}

namespace OrdinaryComparison

theorem values (h : A.OrdinaryComparison P Q X Y)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hP : A.Labellings P) (hQ : A.Labellings Q)
    {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    (hm : RegularParameter.Matches P Q b c) (hb : b.Integral) (hc : c.Integral) :
    X.weighted b = Y.weighted c ∧ X.stable b = Y.stable c := by
  have hproj := hm.project X.projects Y.projects hg hr hP.2.1 hQ.2.1
  refine ⟨(h.1 b c hm hb hc hproj).value_eq, ?_⟩
  have he : X.trivial b = Y.trivial c := by
    funext s
    have hs := hm.restrict (A.restrict s) hg hr (hP.2.2 s) (hQ.2.2 s)
    exact (h.2 s _ _ hs (((A.restrict s).integral_iff b).mpr hb)
      (((A.restrict s).integral_iff c).mpr hc)).value_eq
  exact congrArg A.tower.stable he

variable [Fintype ι]

theorem equation_iff (h : A.OrdinaryComparison P Q X Y)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hP : A.Labellings P) (hQ : A.Labellings Q)
    {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    (hm : RegularParameter.Matches P Q b c) (hb : b.Integral) (hc : c.Integral) :
    X.Equation b ↔ Y.Equation c := by
  obtain ⟨hw, hs⟩ := h.values hg hr hP hQ hm hb hc
  unfold Realization.Equation
  rw [hw, hs]

/-- Surjectivity is used in each direction, without choosing an inverse
between the sets of parameters over the two fields. -/
theorem integral_iff (h : A.OrdinaryComparison P Q X Y)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hP : A.Labellings P) (hQ : A.Labellings Q) :
    (∀ b : IntegralRegularParameter π ρ S, X.Equation b.val) ↔
      ∀ c : IntegralRegularParameter π' ρ S, Y.Equation c.val := by
  constructor
  · intro hx c
    obtain ⟨b, hm, hi⟩ := LabelField.exists_match hg hr hQ.1 hP.1 c.val
    have hb := hi.mpr c.property
    exact (h.equation_iff hg hr hP hQ hm.symm hb c.property).mp (hx ⟨b, hb⟩)
  · intro hy b
    obtain ⟨c, hm, hi⟩ := LabelField.exists_match hg hr hP.1 hQ.1 b.val
    have hc := hi.mpr b.property
    exact (h.equation_iff hg hr hP hQ hm b.property hc).mpr (hy ⟨c, hc⟩)

/-- Transfer from the integral assertion in the first field to every
regular parameter in the second. Only the target field needs the support test. -/
theorem all_of_integral (h : A.OrdinaryComparison P Q X Y)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hP : A.Labellings P) (hQ : A.Labellings Q) (hy : Y.Supported)
    (hx : ∀ b : IntegralRegularParameter π ρ S, X.Equation b.val) :
    ∀ c, Y.Equation c :=
  (Y.all_iff_integral hy).mpr ((h.integral_iff hg hr hP hQ).mp hx)

/-- The standard equation over all rational regular parameters has the
same truth value over the two fields under the ordinary-class comparison. -/
theorem all_iff (h : A.OrdinaryComparison P Q X Y)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hP : A.Labellings P) (hQ : A.Labellings Q) (hx : X.Supported) (hy : Y.Supported) :
    (∀ b, X.Equation b) ↔ ∀ c, Y.Equation c := by
  rw [X.all_iff_integral hx, Y.all_iff_integral hy]
  exact h.integral_iff hg hr hP hQ

end OrdinaryComparison

end StandardDiagram

end Langlands.Endoscopy.Weighted
