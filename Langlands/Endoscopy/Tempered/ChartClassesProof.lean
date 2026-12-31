import Langlands.Endoscopy.Tempered.ChartClassesStatement
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.RegularTransferMeasures

/-! # From intersections with a chart to measured rational classes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration BaseChange MulAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g i j

namespace ChartRows

section Measures

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G}

omit [SecondCountableTopology G] in
private theorem unique {S : Subgroup G} (hc : IsClosed (S : Set G))
    {a b : Measure S} [a.IsHaarMeasure] [a.IsMulRightInvariant] [b.IsMulRightInvariant]
    {q q' : Measure (LeftQuotient S)} (h : a = b)
    (hq : IsCompatible S μ a q) (hq' : IsCompatible S μ b q') : q = q' := by
  subst b
  exact IsCompatible.unique hc hq hq'

private theorem unit_eq {S Z : Subgroup G} (h : S = Z) (hc : IsClosed (Z : Set G))
    (k : HasLargestCompactOpenSubgroup S) [k.haar.IsMulRightInvariant]
    (q : Measure (LeftQuotient S)) (hq : IsCompatible S μ k.haar q)
    {C : Subgroup G} (a : HasLargestCompactOpenSubgroup C) (e : C ≃ₜ* Z)
    {b : Measure C} (hb : b = a.haar) [(b.map e).IsMulRightInvariant]
    (q' : Measure (LeftQuotient Z)) (hq' : IsCompatible Z μ (b.map e) q') :
    (⟨S, _, q⟩ : Σ U : Subgroup G, Σ m : MeasurableSpace (LeftQuotient U), @Measure _ m) =
      ⟨Z, _, q'⟩ := by
  subst Z
  have : LocallyCompactSpace S := hc.locallyCompactSpace
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  have he : k.haar = b.map e := by rw [hb, a.map_haar k e]
  rw [unique hc he hq hq']

private theorem measure_eq [T2Space G] [μ.IsHaarMeasure]
    {I : Type i} (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)
    {Y : Type} [TopologicalSpace Y] [MulAction G Y] (X : OrbitTerm μ Y)
    (y w : G) (h : stabilizer G X.x =
      twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) w y))
    (hu : X.UnitVolume)
    (hn : IsCentralizerNormalized (MonoidHom.id G) y μ (T.centralizerMeasure y) (T.quotientMeasure y))
    (hy : ∃ k : HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id G) y),
      T.centralizerMeasure y = k.haar) : X.quotientMeasure = transported T y w := by
  obtain ⟨k, hk, q, hq, hX⟩ := hu
  obtain ⟨a, ha⟩ := hy
  obtain ⟨_, hi, hn⟩ := hn
  have hc := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id
    (twistedConj (MonoidHom.id G) w y)
  have hm := isCompatible_twistedQuotientConj (MonoidHom.id G) w y
    (T.centralizerMeasure y) μ (T.quotientMeasure y) hn
  exact hX.trans (unit_eq h hc k q hq a (twistedCentralizerConj (MonoidHom.id G) w y) ha _ hm)

end Measures

section Geometry

variable {G : Type g} [Group G] [TopologicalSpace G]
    {F : Type} [Field F] {Y : Type} [TopologicalSpace Y] [AddCommGroup Y] [Module F Y]
    [MulAction G Y] {e : OpenPartialHomeomorph Y G} {t : Fˣ}

private def Through (e : OpenPartialHomeomorph Y G) (t : Fˣ) (x : Y) (y : G) : Prop :=
  ∃ w u : G, t ^ 2 • (u⁻¹ • x) ∈ e.source ∧
    e (t ^ 2 • (u⁻¹ • x)) = u⁻¹ * (w⁻¹ * y * w) * u

private theorem through {x : Y} {y u v : G}
    (hx : t ^ 2 • (u⁻¹ • x) ∈ e.source)
    (hy : e (t ^ 2 • (u⁻¹ • x)) = v⁻¹ * y * v) : Through e t x y := by
  refine ⟨v * u⁻¹, u, hx, ?_⟩
  rw [hy]
  group

private theorem transporter [SMulCommClass G F Y] (he : ConjugacyChart e)
    {x z : Y} {y p u v : G}
    (hx : t ^ 2 • (u⁻¹ • x) ∈ e.source)
    (hy : e (t ^ 2 • (u⁻¹ • x)) = u⁻¹ * y * u)
    (hz : t ^ 2 • (v⁻¹ • z) ∈ e.source)
    (hp : e (t ^ 2 • (v⁻¹ • z)) = v⁻¹ * p * v) (g : G) :
    g⁻¹ * y * g = p ↔ g⁻¹ • x = z := by
  have h := he _ hx _ hz (u⁻¹ * g * v)
  have hg : (u⁻¹ * g * v)⁻¹ * (u⁻¹ * y * u) * (u⁻¹ * g * v) =
      v⁻¹ * (g⁻¹ * y * g) * v := by group
  have hs : (u⁻¹ * g * v)⁻¹ • (t ^ 2 • (u⁻¹ • x)) = t ^ 2 • (v⁻¹ • (g⁻¹ • x)) := by
    rw [smul_comm, ← mul_smul]
    simp [mul_smul]
  rw [hy, hp, hg, hs] at h
  rw [mul_right_cancel_iff, mul_left_cancel_iff, (MulAction.injective (t ^ 2)).eq_iff,
    (MulAction.injective v⁻¹).eq_iff] at h
  exact h

private theorem same_lie [SMulCommClass G F Y] (he : ConjugacyChart e)
    {x z : Y} {y : G} (h : Through e t x y) (h' : Through e t z y) :
    ∃ g : G, g⁻¹ • x = z := by
  obtain ⟨w, u, hx, hy⟩ := h
  obtain ⟨w', v, hz, hp⟩ := h'
  exact ⟨w⁻¹ * w', (transporter he hx hy hz hp _).mp (by group)⟩

private theorem same_group [SMulCommClass G F Y] (he : ConjugacyChart e)
    {x : Y} {y p : G} (h : Through e t x y) (h' : Through e t x p) :
    ∃ g : G, g⁻¹ * y * g = p := by
  obtain ⟨w, u, hx, hy⟩ := h
  obtain ⟨w', v, hz, hp⟩ := h'
  have h1 := (transporter he hx hy hz hp 1).mpr (by simp)
  simp only [inv_one, one_mul, mul_one] at h1
  refine ⟨w * w'⁻¹, ?_⟩
  calc
    _ = w' * (w⁻¹ * y * w) * w'⁻¹ := by group
    _ = p := by rw [h1]; group

end Geometry
end ChartRows

open ChartRows

/-- The chart bijects the two lists of rational classes and identifies
their quotient measures after moving each group representative. -/
theorem chartClasses : ChartClassesStatement.{g,i,j} := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ _ μ _ I T Y _ _ _ _ _ e d γ t A
    he hT hA hU sepA sepT hitA hitT cover weight
  have left (i : Fin A.count) : ∃ j, Through e t (A.term i).x (T.rep γ j) := by
    obtain ⟨u, hu⟩ := hitA i
    obtain ⟨j, v, hv⟩ := (cover _ hu).mp ⟨i, u, rfl⟩
    exact ⟨j, through hu hv.symm⟩
  have right (j : T.Rep γ) : ∃ i, Through e t (A.term i).x (T.rep γ j) := by
    obtain ⟨v, hv⟩ := hitT j
    have hh := e.symm.mapsTo hv
    obtain ⟨i, u, hu⟩ := (cover _ hh).mpr ⟨j, v, (e.right_inv hv).symm⟩
    exact ⟨i, through (hu.symm ▸ hh) (by rw [hu, e.right_inv hv])⟩
  choose f hf using left
  have bij : Function.Bijective f := by
    constructor
    · intro i i' h
      have hi := hf i
      rw [h] at hi
      obtain ⟨g, hg⟩ := same_lie he hi (hf i')
      exact sepA _ _ g hg
    · intro j
      obtain ⟨i, hi⟩ := right j
      obtain ⟨g, hg⟩ := same_group he (hf i) hi
      exact ⟨i, sepT _ _ g hg⟩
  refine ⟨Equiv.ofBijective f bij, fun i => ?_⟩
  obtain ⟨w, u, hx, hy⟩ := hf i
  refine ⟨weight i (f i) u (w * u) hx (by rw [hy]; group), w, ?_, u, hx, hy⟩
  refine measure_eq T (A.term i) (T.rep γ (f i)) w ?_ (hA i) (hT γ (f i)) (hU (f i))
  ext g
  change g • (A.term i).x = (A.term i).x ↔
    g⁻¹ * (w⁻¹ * T.rep γ (f i) * w) * g = w⁻¹ * T.rep γ (f i) * w
  rw [transporter he hx hy hx hy g, inv_smul_eq_iff, eq_comm]

end Langlands.Endoscopy.Tempered
