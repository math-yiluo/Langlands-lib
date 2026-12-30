import Langlands.Endoscopy.CoTempered.FlagMoving
import Langlands.Endoscopy.GenericIntertwining.SelectedNonvanishingProof

/-! # Open cell tests on a moving induced representation -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped Classical ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open GenericIntertwining Induction Plancherel.StandardIntertwining Mixed

universe g r
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open private cell cell_continuous cell_one cutoff_cell from
  Langlands.Endoscopy.GenericIntertwining.SelectedNonvanishingProof

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K} {m : Parameters b k}

/-- The zero set of a flat section is independent of the parameter. -/
theorem chart_zero (A : Series.{g,r,0} (Parameters b k) K) (m p : Parameters b k)
    (f : (A.induced m).Sec) (x : G) (h : f.1.1 x = 0) : (A.chart m p f).1.1 x = 0 := by
  obtain ⟨a,u,rfl⟩ := A.iwasawa x
  have hz := f.1.2 a⁻¹ (a.val * u.val)
  erw [inv_mul_cancel_left, h, map_zero] at hz
  erw [(A.chart m p f).1.2 a u.val, chart_eval, hz, map_zero]

/-- A nonzero section at one and closure under locally constant coarse cutoffs. -/
def Cutoffs (A : Series.{g,r,0} (Parameters b k) K) (m : Parameters b k)
    (Q : Subgroup G) (Z : Set (A.induced m).Sec) : Prop :=
  (∃ f ∈ Z, f.1.1 1 ≠ 0) ∧ ∀ f ∈ Z, ∀ C : Set (LeftQuotient Q),
    IsCompact C → IsOpen C → ∃ g ∈ Z, ∀ x, g.1.1 x = if quotientMap Q x ∈ C then f.1.1 x else 0

variable {w : Lift A.D B.D} [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- A single compact-picture vector with constant raw integral over the
whole convergence region. -/
structure CellTest (A B : Series.{g,r,0} (Parameters b k) K) (m : Parameters b k)
    (w : Lift A.D B.D) [MeasurableSpace w.domain] (μ : Measure w.domain)
    (Z : Set (A.induced m).Sec) where
  f : (A.induced m).Sec
  mem : f ∈ Z
  a : A.A
  ne : a ≠ 0
  S : Set w.domain
  op : IsOpen S
  inhabited : S.Nonempty
  finite : μ S < ⊤
  inside : ∀ x ∈ S, ∃ z : B.D.N, (Quotient.mk _ z : w.domain) = x ∧
    ∀ p, (A.chart m p f).1.1 (w.rep⁻¹ * z.val * w.rep) = a
  outside : ∀ y : B.D.N, Quotient.mk _ y ∉ S →
    ∀ p, (A.chart m p f).1.1 (w.rep⁻¹ * y.val * w.rep) = 0

namespace CellTest
variable {μ : Measure w.domain} {Z : Set (A.induced m).Sec}

omit [BorelSpace w.domain] in
theorem exists_test (Q U : Subgroup G) (hN : A.D.N ≤ Q) (hQ : IsClosed (Q : Set G))
    (he : IsOpenEmbedding (fun z : Q × U => (z.1 : G) * (z.2 : G)))
    (hr : ∀ y : B.D.N, ∃ z : B.D.N, (Quotient.mk _ z : w.domain) = Quotient.mk _ y ∧
      w.rep⁻¹ * z.val * w.rep ∈ U)
    [IsLocallyFiniteMeasure μ] (h : A.Cutoffs m Q Z) : Nonempty (CellTest A B m w μ Z) := by
  obtain ⟨⟨f,hf,hn⟩, cut⟩ := h
  let a := f.1.1 1
  let V := {y : B.D.N | f.1.1 (cell w y) = a} ∩ (cell w ⁻¹' (K : Set G))
  have ho : IsOpen V := (((eval_isLocallyConstant _ _ f).isOpen_fiber a).preimage
    (cell_continuous w)).inter (K.isOpen.preimage (cell_continuous w))
  have h1 : (1 : B.D.N) ∈ V := by
    change f.1.1 (cell w 1) = a ∧ cell w 1 ∈ K
    rw [cell_one]
    exact ⟨rfl, K.one_mem⟩
  obtain ⟨C,hC,hO,S,hS,hne,hfin,hmem,hrep⟩ := cutoff_cell w Q U hN hQ he hr μ V ho h1
  obtain ⟨g,hg,hg'⟩ := cut f hf C hC hO
  refine ⟨⟨g,hg,a,hn,S,hS,hne,hfin,?_,?_⟩⟩
  · intro x hx
    obtain ⟨z,⟨ha,hk⟩,hz,hc⟩ := hrep x hx
    refine ⟨z,hz,fun p => (A.chart_eval m p g ⟨cell w z,hk⟩).trans ?_⟩
    exact (hg' _).trans ((ite_eq_left hc).trans ha)
  · intro y hy p
    apply A.chart_zero
    exact (hg' _).trans (ite_eq_right (mt (hmem y) hy))

variable (T : CellTest A B m w μ Z)

def value : A.A := ((μ T.S).toReal : ℂ) • T.a

omit [BorelSpace w.domain] in
theorem value_ne [μ.IsOpenPosMeasure] : T.value ≠ 0 := by
  have hm : ((μ T.S).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (T.op.measure_pos μ T.inhabited).ne' T.finite.ne).ne'
  exact smul_ne_zero hm T.ne

theorem integral [T2Space G] (p : Parameters b k) (J : StandardIntegral w (A.twisted p))
    (hμ : J.measure = μ) : (J.weyl (A.chart m p T.f)).1.1 w.rep = T.value := by
  obtain ⟨F,hF,hi⟩ := J.realizes (A.chart m p T.f) w.rep
  have he : F = T.S.indicator (fun _ => T.a) := by
    funext t
    by_cases ht : t ∈ T.S
    · obtain ⟨z,rfl,hz⟩ := T.inside t ht
      rw [Set.indicator_of_mem ht, hF]
      exact hz p
    · obtain ⟨y,rfl⟩ := Quotient.exists_rep t
      rw [Set.indicator_of_notMem ht, hF]
      exact T.outside y ht p
  rw [he, hμ] at hi
  exact hi.unique (compactCofinal A.closedLevi) (A.twisted p).property
    (hasIntegral_indicator_const (A.twisted p).representation μ T.op.measurableSet T.finite.ne T.a)

end CellTest

namespace IntegralData
open Plancherel
variable (L : A.IntegralData B)

/-- A presentation of the normalizing multiplier with a unit at the mark.
It need only agree with the scalar in the initial chamber. -/
def UnitAt (L : A.IntegralData B) (m : Parameters b k) : Prop :=
  ∃ a q : Parameters b k → ℂ, AnalyticOnNhd ℂ a Set.univ ∧ AnalyticOnNhd ℂ q Set.univ ∧
    a m ≠ 0 ∧ q m ≠ 0 ∧ ∀ p (h : A.χ p ∈ L.Ω), q p * L.scalar ⟨_,h⟩ = a p

theorem unitAt_of_ratio (a q : unramifiedRegularFunctions A.ν)
    (ha : a.val (A.χ m) ≠ 0) (hq : q.val (A.χ m) ≠ 0)
    (hn : ∀ z : L.Ω, q.val z.val ≠ 0)
    (he : ∀ z : L.Ω, L.scalar z = a.val z.val / q.val z.val) : L.UnitAt m := by
  refine ⟨_,_,L.entire.regular a,L.entire.regular q,ha,hq,fun p h => ?_⟩
  rw [he]
  exact mul_div_cancel₀ _ (hn ⟨_,h⟩)

private theorem regular_ne {d n : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : AnalyticOnNhd ℂ n Set.univ) (hm : d m ≠ 0) (hu : L.UnitAt m)
    (c : ℂ) (hc : c ≠ 0)
    (he : ∀ p (h : A.χ p ∈ L.Ω), d p ≠ 0 → n p = d p * (L.scalar ⟨_,h⟩ * c)) :
    n m ≠ 0 := by
  obtain ⟨a,q,ha,hq,ham,_,hs⟩ := hu
  have h : ∃ z, (∀ᶠ p in 𝓝 z, A.χ p ∈ L.Ω) ∧ d z ≠ 0 := by
    by_contra! hz
    exact hm (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ L.x) (L.chamber.eventually_nhds.mono fun p hp => hz p hp) (Set.mem_univ m))
  obtain ⟨z,hz,hz'⟩ := h
  have eq : q m * n m = d m * (a m * c) := by
    refine (hq.mul hn).eqOn_of_preconnected_of_eventuallyEq
      (hd.mul (ha.mul analyticOnNhd_const)) isPreconnected_univ (Set.mem_univ z) ?_ (Set.mem_univ m)
    filter_upwards [hz,(hd z trivial).continuousAt.eventually_ne hz'] with p hp hp'
    change q p * n p = d p * (a p * c)
    rw [he p hp hp', ← hs p hp]
    ring
  exact right_ne_zero_of_mul (eq.trans_ne (mul_ne_zero hm (mul_ne_zero ham hc)))

variable [T2Space G] [MeasurableSpace L.change.w.domain] [BorelSpace L.change.w.domain]
  {μ : Measure L.change.w.domain} {Z : Set (A.induced m).Sec}

/-- Continue just one scalar coefficient. The raw integral is only
used on the initial open set, while the nonzero value is at the mark. -/
theorem test_ne [μ.IsOpenPosMeasure] (T : CellTest A B m L.change.w μ Z)
    (measure : ∀ z, (L.J z).measure = μ)
    (hk : L.change.w.rep ∈ K)
    (id : ∀ p (v : A.A), L.change.identify p v = L.change.identify m v)
    {d : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (hm : d m ≠ 0)
    (reg : Cleared A.frame B.frame L.arrow d) (hu : L.UnitAt m) :
    L.arrow m T.f ≠ 0 := by
  let v : B.A := L.change.identify m T.value
  have hv : v ≠ 0 := (map_ne_zero_iff _ (L.change.identify m).injective).mpr T.value_ne
  obtain ⟨ℓ,hℓ⟩ : ∃ ℓ : Module.Dual ℂ B.A, ℓ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp h)
  let test : Module.Dual ℂ (B.induced m).Sec :=
    { toFun := fun f => ℓ (f.1.1 L.change.w.rep)
      map_add' := fun _ _ => map_add ℓ _ _
      map_smul' := fun c f => map_smul ℓ c (f.1.1 L.change.w.rep) }
  obtain ⟨n,hn,hn'⟩ := cleared_mark (A := A) (B := B) reg T.f test
  have hnz : n m ≠ 0 := by
    refine L.regular_ne hd hn hm hu _ hℓ ?_
    intro p hp hp'
    rw [← hn' p hp']
    congr 1
    change ℓ ((B.chart p m (L.arrow p (A.chart m p T.f))).1.1 L.change.w.rep) = _
    rw [B.chart_eval p m _ ⟨_,hk⟩, L.initial_value p hp, T.integral p _ (measure _),
      id, map_smul]
    rfl
  intro hz
  apply hnz
  rw [← hn' m hm, chart_self, chart_self, hz, map_zero, mul_zero]

/-- A continued reordering is nonzero on any subspace admitting the
coarse cutoffs, provided its normalizing multiplier is a unit. -/
theorem nonzero_on (Q U : Subgroup G) (hN : A.D.N ≤ Q) (hQ : IsClosed (Q : Set G))
    (he : IsOpenEmbedding (fun z : Q × U => (z.1 : G) * (z.2 : G)))
    (hr : ∀ y : B.D.N, ∃ z : B.D.N,
      (Quotient.mk _ z : L.change.w.domain) = Quotient.mk _ y ∧
      L.change.w.rep⁻¹ * z.val * L.change.w.rep ∈ U)
    (cut : A.Cutoffs m Q Z)
    (vol : ∀ z z', (L.J z).measure = (L.J z').measure)
    (hk : L.change.w.rep ∈ K)
    (id : ∀ p (v : A.A), L.change.identify p v = L.change.identify m v)
    {d : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (hm : d m ≠ 0)
    (reg : Cleared A.frame B.frame L.arrow d) (hu : L.UnitAt m) :
    ∃ f ∈ Z, L.arrow m f ≠ 0 := by
  let t : L.Ω := ⟨A.χ L.x,L.chamber.self_of_nhds⟩
  obtain ⟨T⟩ := CellTest.exists_test (w := L.change.w) (μ := (L.J t).measure) Q U hN hQ he hr cut
  exact ⟨T.f,T.mem,L.test_ne T (fun z => vol z t) hk id hd hm reg hu⟩

end IntegralData
end Langlands.Endoscopy.CoTempered.MainDiagram.Series
