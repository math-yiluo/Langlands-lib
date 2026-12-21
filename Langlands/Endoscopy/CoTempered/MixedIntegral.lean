import Langlands.Endoscopy.CoTempered.ChamberEmbeddingProof
import Langlands.Endoscopy.CoTempered.ChamberEvaluationProof
import Langlands.Endoscopy.CoTempered.MixedPoles
import Langlands.Endoscopy.CoTempered.MixedLineProof

/-! # Restriction of the dotted operator and the two raw integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory Filter _root_.Topology Mixed
open Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g r m n
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {e : Fin k → ℝ} {Y : UpperSeries.{g,r} b k K}

set_option maxHeartbeats 1200000 in
theorem Series.cleared_onLine (A B : Series.{g,r,0} (Parameters b k) K)
    (T : ∀ p, (A.induced p).act.IntertwiningMap (B.induced p).act)
    {d : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hne : ∃ s, d (exponents b e s) ≠ 0) (h : Cleared A.frame B.frame T d) :
    (A.onLine e).ClearedValues (B.onLine e) (fun s => T (exponents b e s)) := by
  let p := exponents b e
  have hp : AnalyticOnNhd ℂ p Set.univ := by
    intro s _
    apply analyticAt_pi_iff.mpr
    rintro (i | j)
    · exact (analyticAt_id.add analyticAt_const).sub analyticAt_const
    · exact analyticAt_const
  refine ⟨d ∘ p, hd.comp hp (Set.mapsTo_univ _ _), hne, ?_⟩
  intro f u ω
  change (A.induced (p 0)).Sec at f
  change Module.Dual ℂ B.A at ω
  let ℓ : Module.Dual ℂ (B.induced 0).Sec :=
    ω.comp ((LinearMap.proj u).comp (B.restrict 0))
  obtain ⟨a, ha, he⟩ := h (A.chart (p 0) 0 f) ℓ
  refine ⟨a ∘ p, ha.comp hp (Set.mapsTo_univ _ _), ?_⟩
  intro s hs
  change d (p s) * ω ((T (p s) (A.chart (p 0) (p s) f)).1.1 u.val) = a (p s)
  rw [← he (p s) hs]
  change _ = d (p s) * ω ((B.chart (p s) 0
    (T (p s) (A.chart 0 (p s) (A.chart (p 0) 0 f)))).1.1 u.val)
  rw [A.chart_chart, B.chart_eval]

namespace Mixed.UpperSeries.Presentations

theorem cleared_bottom (R : Y.Presentations e) (J : Y.Images e) :
    J.diagram.left.P₀.ClearedValues J.diagram.right.P₀ J.bottom := by
  refine Y.P₀.cleared_onLine Y.wP₀ Y.bottom (e := e)
    (R.entire.mul (poles_entire (R.roots.map Euler.factor))) ?_ R.bottom
  exact ((mixedLine b e Y.rectangle K Y.models R.common (R.roots.map Euler.factor)
    R.entire R.nonzero R.five R.bottom).2.mono fun _ h => h.1).exists

end Mixed.UpperSeries.Presentations

variable {P L N : Subgroup G} {O : OuterParabolic P L N}

/-- Identify the two maximal models and the two refined models with
the section spaces for the same reflection. The two inducing inclusions
have the same value at the identity in these coordinates. -/
structure ChamberCoordinates (D : WeylDiagram.{g,r} K) (R : Reflection O) (s : ℂ) where
  π : SmoothRep.{0,g,m} ℂ L
  σ : SmoothRep.{0,g,n} ℂ R.fine.M
  source : (D.I.induced s).act.Equiv ((Reflection.outer O).ind π.representation)
  target : ((D.I.translate D.w).induced s).act.Equiv
    ((Reflection.outer O).ind (R.onOuter.act π.representation))
  source₀ : (D.left.P₀.induced s).act.Equiv (R.inner.ind σ.representation)
  target₀ : (D.right.P₀.induced s).act.Equiv (R.inner.ind (R.onInner.act σ.representation))
  outer : D.I.A ≃ₗ[ℂ] π
  left : D.left.P₀.A →ₗ[ℂ] σ
  right : D.right.P₀.A →ₗ[ℂ] σ
  source_eval : ∀ f, (source f).1.1 1 = outer (f.1.1 1)
  target_eval : ∀ f, (target f).1.1 1 = outer (f.1.1 1)
  source₀_eval : ∀ f, (source₀ f).1.1 1 = left (f.1.1 1)
  target₀_eval : ∀ f, (target₀ f).1.1 1 = right (f.1.1 1)
  same : ∀ x, left (D.left.atOne x) = right (D.right.atOne x)

namespace ChamberCoordinates
variable [SecondCountableTopology G] {D : WeylDiagram.{g,r} K} {R : Reflection O} {s : ℂ}
  (C : ChamberCoordinates.{g,r,m,n} D R s)

set_option maxHeartbeats 1500000 in
/-- Recover the common embedding on the inducing modules from the
identity evaluations in the compact picture. -/
theorem embedding :
    ∃! j : C.π.representation.IntertwiningMap (R.fine.inside C.σ).representation,
      Function.Injective j ∧
      (∀ f x, (C.source₀ (D.left.includeImage s f)).1.1 x = (j ((C.source f).1.1 x)).1.1 1) ∧
      (∀ f x, (C.target₀ (D.right.includeImage s f)).1.1 x = (j ((C.target f).1.1 x)).1.1 1) := by
  apply (chamberEmbedding R (F := D.compact.fiber s) C.π C.σ
    C.source C.target C.source₀ C.target₀).mp
  intro f h he
  have hv := C.outer.injective ((C.source_eval f).symm.trans (he.trans (C.target_eval h)))
  refine (C.source₀_eval (D.left.includeImage s f)).trans
    (Eq.trans ?_ (C.target₀_eval (D.right.includeImage s h)).symm)
  refine (congrArg C.left (D.left.values s f 1)).trans
    (Eq.trans (C.same _) (Eq.trans ?_ (congrArg C.right (D.right.values s h 1)).symm))
  exact congrArg (fun x => C.right (D.right.atOne x)) hv

variable [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
  [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
  {μN : Measure N} {B : (D.compact.fiber s).Bottom} {a d : ℂ}

/-- Separate realizations for the two normalized operators in the given
coordinates, with both measures obtained from the same radical. -/
def Realizes (μN : Measure N) (B : (D.compact.fiber s).Bottom) (a d : ℂ) : Prop :=
  (∃ J, R.onOuter.Realizes C.π.representation (R.maximalMeasure μN) J ∧
    ∀ f, C.target (D.maximal s f) = a • J (C.source f)) ∧
  ∃ J₀, R.onInner.Realizes C.σ.representation (R.refinedMeasure μN) J₀ ∧
    ∀ f, C.target₀ (B f) = d • J₀ (C.source₀ f)

set_option maxHeartbeats 1900000 in
theorem atOne (ha : a ≠ 0) (hd : d ≠ 0) (h : C.Realizes μN B a d) :
    Nonempty (ChamberAtOne.{g,r,m,n} R μN B a d) := by
  obtain ⟨j, ⟨hj, hl, hr⟩, _⟩ := C.embedding
  obtain ⟨⟨J, hJ, eJ⟩, J₀, h₀, e₀⟩ := h
  obtain ⟨_, _, _, _, hm, hf⟩ := radicalCoordinates.{g,m,n} R μN
  refine ⟨⟨C.π, C.σ, j, hj, C.source, C.target, C.source₀, C.target₀,
    fun f => hl f 1, fun f => hr f 1, ?_, ?_⟩⟩
  · intro f
    have eq := congrArg (fun y => a⁻¹ • y) (eJ f)
    rw [inv_smul_smul₀ ha] at eq
    have hval := (hm _ J).mp hJ (C.source f)
    rw [← eq] at hval
    exact hval
  · intro f
    have eq := congrArg (fun y => d⁻¹ • y) (e₀ f)
    rw [inv_smul_smul₀ hd] at eq
    have hval := (hf _ J₀).mp h₀ (C.source₀ f)
    rw [← eq] at hval
    exact hval

end ChamberCoordinates

set_option maxHeartbeats 2200000 in
/-- The bottom denominator comes from the six mixed presentations. The
maximal denominator and the two separate integral formulas are inputs. -/
theorem Mixed.UpperSeries.Presentations.integralLine [SecondCountableTopology G]
    (H : Y.Presentations e) (J : Y.Images e) (R : Reflection O)
    [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    (μN : Measure N) [μN.IsHaarMeasure] (X : StarFactors.{u})
    (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    {l : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) l)
    (I : G → InversionFields X.ψF)
    (hM : Y.P₀.D.M = R.fine.M) (hc : IsClosed (R.fine.M : Set G))
    (hm : J.I.ClearedValues (J.I.translate J.w) J.maximal)
    {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty)
    (hcvg : ∀ s ∈ U, X.maximalMultiplier μ T (I R.w) s ≠ 0 →
      X.refinedMultiplier μ T (I R.w) s ≠ 0 →
      ∃ C : ChamberCoordinates.{g,r,m,n} J.diagram R s,
        C.Realizes μN (J.bottom s) (X.maximalMultiplier μ T (I R.w) s)
          (X.refinedMultiplier μ T (I R.w) s)) :
    ∃ w₀ : J.diagram.left.P₀.model.Lift, w₀.rep = R.w ∧
      Nonempty (IntegralLine.{g,r,m,n} R J.diagram.compact.charts J.bottom
        (X.maximalMultiplier μ T (I R.w)) (X.refinedMultiplier μ T (I R.w))) := by
  apply (chamberEvaluation.{u,g,r,m,n} R μN).2 J.diagram.compact J.bottom X μ T I
    hM hc hm (H.cleared_bottom J) U ho hu
  intro s hs ha hd
  obtain ⟨C, hC⟩ := hcvg s hs ha hd
  exact C.atOne ha hd hC

end Langlands.Endoscopy.CoTempered.MainDiagram
