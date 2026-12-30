import Langlands.Endoscopy.GenericIntertwining.CellGallery
import Langlands.Endoscopy.GenericIntertwining.CellRays

/-! # From reflected convergence rays to the measured wall calculations -/

noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate Classical
namespace Langlands.Endoscopy.GenericIntertwining
open Whittaker

universe g u

theorem ShahidiStep.ray_reflection {c : ℂ} (hr : conj c = c) :
    Tendsto (fun z : ℂ => -conj z) (ray c) (ray (-c)) := by
  rw [Tendsto, ray, ray, Filter.map_map]
  have he : (fun z : ℂ => -conj z) ∘ (fun t : ℝ => (t : ℂ) / c) =
      fun t : ℝ => (t : ℂ) / -c := by
    funext t
    simp only [Function.comp_apply, map_div₀, Complex.conj_ofReal, hr, div_neg]
  rw [he]

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K U : Subgroup G} {χ : U →* ℂˣ}

namespace LeviParabolic
variable {M : Subgroup G} {Q R : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {J : ∀ z, SameLeviFamily M (π z)}

/-- Only the integral at the identity in the target is required. -/
def IntegralAtOne (Q R : LeviParabolic M) (τ : Representation ℂ M V)
    [MeasurableSpace (WeylQuotient Q.N R.N 1)] (ξ : Measure (WeylQuotient Q.N R.N 1))
    (I : (Q.toParabolic.ind τ).IntertwiningMap (R.toParabolic.ind τ)) : Prop :=
  ∀ f, HasWeylIntegral τ Q.N R.N 1 ξ (Q.toParabolic.eval τ f) 1 (R.toParabolic.eval τ (I f) 1)

theorem IntegralAtOne.realizes {τ : Representation ℂ M V}
    [MeasurableSpace (WeylQuotient Q.N R.N 1)] {ξ : Measure (WeylQuotient Q.N R.N 1)}
    {I : (Q.toParabolic.ind τ).IntertwiningMap (R.toParabolic.ind τ)}
    (h : Q.IntegralAtOne R τ ξ I) : Q.Realizes R τ ξ I := by
  intro f x
  obtain ⟨F, he, hi⟩ := h (Q.toParabolic.ind τ x f)
  refine ⟨F, ?_, ?_⟩
  · intro y
    rw [he, mul_one]
    rfl
  · rw [I.isIntertwining _ _ x f] at hi
    change HarmonicAnalysis.SmoothWeakIntegral.HasIntegral τ ξ F
      (R.toParabolic.eval τ (I f) (1 * x)) at hi
    rwa [one_mul] at hi

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace M]
    {a : Q.ChamberCell K π U χ} {b : R.ChamberCell K π U χ}

/-- Simultaneous reflected realization uses the same two measures as the
separate integrations. For a real slope the two rays are reflections. -/
inductive RayPair (K : Subgroup G) (Q R : LeviParabolic M)
    (J : ∀ z, SameLeviFamily M (π z)) (c : ℂ) : Prop where
  | of_exchange [MeasurableSpace M] [BorelSpace M]
      [MeasurableSpace Q.N] [BorelSpace Q.N] [MeasurableSpace R.N] [BorelSpace R.N]
      [MeasurableSpace (WeylQuotient Q.N R.N 1)] [MeasurableSpace (WeylQuotient R.N Q.N 1)]
      {Z X Y : Type g} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
      {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
      {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant]
      {μR : Measure R.N} [SFinite μR] [μR.IsMulLeftInvariant] [μR.IsMulRightInvariant]
      {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
      {ξ : Measure (WeylQuotient Q.N R.N 1)} {ξ' : Measure (WeylQuotient R.N Q.N 1)}
      (r : RadicalExchange K Q R μM μQ μR ν₀ ν ν' ξ ξ')
      (hf : ∀ᶠ z in ShahidiStep.ray c, Q.IntegralAtOne R (π z) ξ (J z Q R))
      (hb : ∀ᶠ z in ShahidiStep.ray (-c), R.IntegralAtOne Q (π z) ξ' (J z R Q))

private theorem calculates_on_ray {c : ℂ} (hc : c ≠ 0) (hs : ∀ z, IsSmooth (π z))
    [MeasurableSpace (WeylQuotient Q.N R.N 1)] {ξ : Measure (WeylQuotient Q.N R.N 1)}
    (hi : ∀ᶠ z in ShahidiStep.ray c, Q.IntegralAtOne R (π z) ξ (J z Q R))
    (Y : R.FlatPicture K π) {C : ℂ → ℂ} {e : ℂ}
    (h : ∃ᶠ z in ShahidiStep.ray c, C z * b.form z (J z Q R (a.test z)) = e) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q.Realizes R (π z) ξ (J z Q R) ∧
      ∃ hπ : IsSmooth (π z), a.Calculates b ξ hπ (C z) e := by
  refine ((h.and_eventually hi).mono ?_).filter_mono (ShahidiStep.ray_le hc)
  rintro z ⟨hz, hj⟩
  obtain ⟨f, hf, he, hv⟩ := a.iterated_spec b (hs z) hj.realizes Y
  refine ⟨hj.realizes, hs z, f, fun _ => 1, hf, analyticOnNhd_const, ?_, one_ne_zero, ?_⟩
  · intro t ht
    rw [one_mul, (he t ht).2]
  · rwa [hv, one_mul]

theorem RayPair.calculations {c : ℂ} (r : RayPair K Q R J c) (hc : c ≠ 0) (hr : conj c = c)
    (hs : ∀ z, IsSmooth (π z)) (X : Q.FlatPicture K π) (Y : R.FlatPicture K π)
    {C D : ℂ → ℂ} {e : ℂ}
    (hf : ∃ᶠ z in ShahidiStep.ray c, C z * b.form z (J z Q R (a.test z)) = e)
    (hb : ∃ᶠ z in ShahidiStep.ray (-c), D z * a.form z (J z R Q (b.test z)) = 1) :
    CellCalculations a b J 0 0 C D e := by
  cases r with
  | of_exchange m u v =>
    refine .of_exchange m (calculates_on_ray hc hs u Y hf)
      (calculates_on_ray (neg_ne_zero.mpr hc) hs v X hb) ⟨0, ?_⟩
    have h := u.and ((ShahidiStep.ray_reflection hr).eventually v)
    exact (h.frequently.mono fun _ hz => ⟨hz.1.realizes, hz.2.realizes⟩).filter_mono
      (ShahidiStep.ray_le hc)

end LeviParabolic

namespace PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,u} F E m} {D P : Parabolic G} {w : Lift D P}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {η : Type*} {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M}
    [LocallyCompactSpace D.M] {π : ℂ → Representation ℂ D.M V}
    {J : ∀ z, SameLeviFamily D.M (π z)}
    {a : Q.ChamberCell K π U χ} {b : R.ChamberCell K π U χ}

/-- The analytic scalar calculations on a wall can be replaced by geometric
reductions of the two translated operators along the positive strip rays. -/
structure RayWall (W : x.WeylWeights w d l k ι η) (J : ∀ z, SameLeviFamily D.M (π z))
    (a : Q.ChamberCell K π U χ) (b : R.ChamberCell K π U χ) where
  word : W.WallWord Q R 0
  dual : word.DualWord 0
  real : conj word.slope = word.slope
  pair : LeviParabolic.RayPair K Q R J word.slope
  forward : ∃ᶠ z in ShahidiStep.ray word.slope,
    (∀ i ∈ word.steps, i.InStrip (word.slope * z)) →
    ∃ e : W.WallChart Q R (π z) (a.form z) (b.form z),
      InversionField.CellReduction F E x.e x.ε x.ψ x.μ x.ν e.χ (word.slope * z)
        (e.c.shifted e.e) (e.shifted (J z)) word.steps
  backward : ∃ᶠ z in ShahidiStep.ray (-word.slope),
    (∀ i ∈ dual.steps, i.InStrip (-word.slope * z)) →
    ∃ e : W.WallChart Q R (π z) (a.form z) (b.form z),
      InversionField.CellReduction F E x.e x.ε x.ψ x.μ x.ν e.χ (-word.slope * z)
        e.returnLift (e.returning (J z)) dual.steps
  generic : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (π z)) ∧
    (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible

namespace RayWall
variable (r : W.RayWall J a b)

theorem calculations (hs : ∀ z, IsSmooth (π z)) (X : Q.FlatPicture K π) (Y : R.FlatPicture K π) :
    LeviParabolic.CellCalculations a b J 0 0
      (fun z => (r.word.steps.map fun i => i.coefficient x.oppositeLambda (r.word.slope * z)).prod)
      (fun z => (r.dual.steps.map fun i => i.coefficient x.oppositeLambda (-r.word.slope * z)).prod)
      (W.wallPinning Q R : ℂ) := by
  refine r.pair.calculations r.word.regular r.real hs X Y ?_ ?_
  · have hS : ∀ᶠ z in ShahidiStep.ray r.word.slope, z ∈ a.S :=
      (ShahidiStep.ray_le r.word.regular).trans nhdsWithin_le_nhds
        (a.continues.openSet.mem_nhds a.continues.zero)
    refine (r.forward.and_eventually ((ShahidiStep.strips r.word.regular r.word.steps).and hS)).mono ?_
    rintro z ⟨hz, ht, ha⟩
    obtain ⟨e, he⟩ := hz ht
    have h := (he.reduces x.system).coefficient (e.c.conjugator.left (π z) (a.test z))
    rw [e.shifted_target, e.shifted_source, a.one ha, mul_one] at h
    exact h
  · have hc := neg_ne_zero.mpr r.word.regular
    have hS : ∀ᶠ z in ShahidiStep.ray (-r.word.slope), z ∈ b.S :=
      (ShahidiStep.ray_le hc).trans nhdsWithin_le_nhds (b.continues.openSet.mem_nhds b.continues.zero)
    refine (r.backward.and_eventually ((ShahidiStep.strips hc r.dual.steps).and hS)).mono ?_
    rintro z ⟨hz, ht, hb⟩
    obtain ⟨e, he⟩ := hz ht
    have h := (he.reduces x.system).coefficient (e.carries.conjugator.left (π z) (b.test z))
    rw [e.return_target, e.return_source, b.one hb] at h
    exact h

def toCellWall (hs : ∀ z, IsSmooth (π z)) (X : Q.FlatPicture K π) (Y : R.FlatPicture K π) :
    W.CellWall J a b := by
  have h := Metric.mem_nhds_iff.mp (inter_mem
    (a.continues.openSet.mem_nhds a.continues.zero)
    (b.continues.openSet.mem_nhds b.continues.zero))
  let δ := h.choose
  have hδ : 0 < δ := h.choose_spec.1
  have hi := h.choose_spec.2
  have h0 : (0 : ℂ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  exact ⟨Metric.ball 0 δ, hi, (convex_ball (0 : ℂ) δ).isPreconnected, Metric.ball_mem_nhds 0 hδ,
    0, 0, h0, h0, r.word, r.dual, r.calculations hs X Y, r.generic⟩

end RayWall

open SameLeviFamily

/-- Assemble the measured gallery directly from the two geometric reductions
on each edge. Smoothness of all the twists follows from one source height. -/
def CellGallery.ofRays {x : PairAssembly.{u,u} F (ConductorExponent.base F) m}
    (W : x.WeylWeights w d l k ι η) {π₀ : Representation ℂ D.M V}
    {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (b : InvariantPositiveForm π₀) (hs : IsSmooth π₀)
    (hr : ∀ i, conj (W.direction i) = W.direction i)
    (hc : ∀ β ∈ positiveWeights W.L, blockExponent W.wt β W.direction ≠ 0 ∧
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
      Nonempty (CenteredDecomposition (W.pair β)))
    (height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π₀ A q) T)
    (hch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (ho : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (cells : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.ChamberCell K (W.twists π₀ A q) U χ)
    (rays : ∀ Q, ∀ hQ : Q ∈ parabolicsWithLevi W.std D.M,
      ∀ R, ∀ hR : R ∈ parabolicsWithLevi W.std D.M,
      chamberDistance W.std D.M Q R = 1 →
      chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
      W.RayWall T (cells Q hQ) (cells R hR)) : W.CellGallery K π₀ A q T U χ := by
  have h := height D.toLevi (framed_membership w W.source W.target).1
  let M₀ : OpenSubgroup D.M := ⟨K.subgroupOf D.M, h.isOpen.preimage continuous_subtype_val⟩
  have hn : ∀ m ∈ M₀, A m = 1 := by
    intro m h₀
    have hv := h.trivial ⟨m, D.split.levi_le m.2⟩ h₀
    change A (D.split.projection ⟨m, D.split.levi_le m.2⟩) = 1 at hv
    rwa [D.split.projection_levi] at hv
  have ht (z : ℂ) : IsSmooth (W.twists π₀ A q z) :=
    isSmooth_unramifiedTwist hs q M₀ hn (W.twist z)
  exact ⟨b, hs, hr, hc, height, hm, hch, ho, cells, fun Q hQ R hR h₁ h₂ =>
    (rays Q hQ R hR h₁ h₂).toCellWall ht ((height Q hQ).picture π₀ q W.twist)
      ((height R hR).picture π₀ q W.twist)⟩
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
