import Langlands.Endoscopy.GenericIntertwining.IteratedProbe
import Langlands.Endoscopy.GenericIntertwining.ResidualOperator

/-! # The two Whittaker equations from scalar iterated integrals -/

noncomputable section
open MeasureTheory Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open Whittaker Langlands.LocalFactor.CommonClosure InversionProduct SignedPermutation ClassicalTable

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} {D P D' : Parabolic G} {π : ℂ → Representation ℂ D.M V}
    {w : Lift D P}

/-- Transport extensions from the parabolic with common Levi by left translation. -/
theorem Lift.targetExtensions (hw : w.rep ∈ K) (ht : w.pullback.HasFlatExtensions K π) :
    P.toLevi.HasFlatExtensions K (fun t => w.act (π t)) := by
  intro z f
  obtain ⟨F, hF, he⟩ := ht z ((w.transports_pullback.conjugator.left (π z)).symm f)
  refine ⟨fun t => w.transports_pullback.conjugator.left (π t) (F t),
    fun t s k hk => hF t s _ (K.mul_mem (K.inv_mem hw) hk), ?_⟩
  exact (congrArg (w.transports_pullback.conjugator.left (π z)) he).trans
    ((w.transports_pullback.conjugator.left (π z)).apply_symm_apply f)

/-- The target presentations for the original and residual representatives
have the same compact restrictions, since the discrepancy is one. -/
theorem Conjugator.residualExtensions (ε : Conjugator D D')
    (ht : P.toLevi.HasFlatExtensions K (fun t => w.act (π t))) :
    P.toLevi.HasFlatExtensions K (fun t => (ε.residual w).act (ε.toLift.act (π t))) := by
  intro z f
  obtain ⟨F, hF, he⟩ := ht z (P.map ((ε.factor w).align (π z)) f)
  let r t := P.map ((ε.factor w).align (π t)).symm (F t)
  have er (t : ℂ) (g : G) : P.eval ((ε.residual w).act (ε.toLift.act (π t))) (r t) g =
      P.eval (w.act (π t)) (F t) g := by
    rw [← (ε.factor w).map_align_eval (π t) rfl (r t) g]
    exact ((ε.factor w).align (π t)).apply_symm_apply _
  refine ⟨r, ?_, ?_⟩
  · intro t s k hk
    exact (er t k).trans ((hF t s k hk).trans (er s k).symm)
  · dsimp only [r]
    rw [he]
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact ((ε.factor w).align (π z)).symm_apply_apply _

variable [MeasurableSpace G] [BorelSpace G]

namespace Lift.JacquetLine

/-- Geometric and multiplicity data for a single source test. -/
structure CellData (y : w.JacquetLine K π) where
  dimension : Module.finrank ℂ (functionals y.U y.ρ (D.ind (π 0))) = 1
  window : y.left.Window y.ρ D K
  smooth : IsSmooth ((π 0).comp D.split.projection)
  v : V
  nonzero : y.ω v ≠ 0

variable {y : w.JacquetLine K π} (a : y.CellData)
    [LocallyCompactSpace D.M] [MeasurableSpace w.domain]

/-- Compute on an accumulating subset of the specified Weyl region. -/
def CellData.Calculations (U : Set ℂ) (μ : Measure w.domain) (C : ℂ → ℂ) : Prop :=
  ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s, z ∈ U ∧ ∃ hs : IsSmooth (π z),
    Nonempty (y.Calculation μ hs (a.window.test y.source a.smooth a.v z) (C z))

def CellData.probe {U : Set ℂ} {μ : Measure w.domain} {C : ℂ → ℂ}
    {J : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z)))}
    (h : a.Calculations U μ C) (hj : ∀ z ∈ U, w.Realizes (π z) μ (J z))
    (ht : P.toLevi.HasFlatExtensions K (fun t => w.act (π t))) : y.Probe J C := by
  apply y.probeOfIterated (μ := μ) J C a.dimension a.window a.smooth a.v a.nonzero ht
  obtain ⟨s, hs, he⟩ := h
  exact ⟨s, hs, he.mono fun z hz => ⟨hj z hz.1, hz.2⟩⟩

end Lift.JacquetLine

namespace PairAssembly.WeylWeights.ReflectedLine

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)} {σ : SignedPermutation m}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {π₀ : Representation ℂ D.M V}
    {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

theorem ordinary_of_iterated [LocallyCompactSpace D.M]
    [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N w.pullback.N 1)]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    (b : W.ReflectedLine K π₀ A q T B)
    (y : w.JacquetLine K (W.twists π₀ A q)) (hw : w.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    {U : Set ℂ} {ν : Measure (WeylQuotient D.N w.pullback.N 1)}
    (hj : ∀ z ∈ U, D.toLevi.Realizes w.pullback (W.twists π₀ A q z) ν (T z D.toLevi w.pullback))
    (a : y.CellData) (hc : a.Calculations U (ν.map w.transports_pullback.quotient)
      (fun z => (x.factors.table.coefficients d l z).prod)) :
    w.WhittakerEquation (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  apply b.ordinary_of_probe y hw h hl he
  refine a.probe hc (fun z hz => w.realizes_normalizedOperator_one _
    ⟨w.transports_pullback.quotient.measurable, rfl⟩ (hj z hz)) ?_
  have ht := (framed_membership w W.source W.target).2
  exact Lift.targetExtensions hw ((b.height _ ht).picture π₀ q W.twist).extensions

theorem exceptional_of_iterated {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    [LocallyCompactSpace D'.M]
    [MeasurableSpace (WeylQuotient D.N w₀.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N w₀.pullback.N 1)]
    [MeasurableSpace w₀.domain] [BorelSpace w₀.domain]
    [MeasurableSpace (ε.residual w₀).domain] [BorelSpace (ε.residual w₀).domain]
    (b : W.ReflectedLine K π₀ A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π₀ A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    {U : Set ℂ} {ν : Measure (WeylQuotient D.N w₀.pullback.N 1)}
    (hj : ∀ z ∈ U, D.toLevi.Realizes w₀.pullback (W.twists π₀ A q z) ν (T z D.toLevi w₀.pullback))
    (a : y.CellData) (hc : a.Calculations U
      ((ν.map w₀.transports_pullback.quotient).map (ε.quotient w₀).symm)
      (fun z => (x.factors.table.coefficients d l z).prod)) :
    w₀.ExceptionalEquation ε (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π₀ A q 0) (y.Ωw 0)) := by
  apply b.exceptional_of_probe y hε hw h hl he
  refine a.probe hc (fun z hz => ε.realizes_untranslate w₀ _
    ⟨(ε.quotient w₀).measurable, ?_⟩ (w₀.realizes_normalizedOperator_one _
      ⟨w₀.transports_pullback.quotient.measurable, rfl⟩ (hj z hz))) ?_
  · rw [Measure.map_map (ε.quotient w₀).measurable (ε.quotient w₀).symm.measurable,
      show (ε.quotient w₀) ∘ (ε.quotient w₀).symm = id from funext (ε.quotient w₀).apply_symm_apply,
      Measure.map_id]
  · have ht := (framed_membership w₀ W.source W.target).2
    exact ε.residualExtensions (Lift.targetExtensions hw
      ((b.height _ ht).picture π₀ q W.twist).extensions)

end PairAssembly.WeylWeights.ReflectedLine
end Langlands.Endoscopy.GenericIntertwining
