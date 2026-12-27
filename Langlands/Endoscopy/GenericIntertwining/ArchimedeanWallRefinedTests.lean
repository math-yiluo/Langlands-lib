import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallTransfer
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotients
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFace
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # A refined calculation of the unnormalized wall product -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RefinementComparison

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift
open _root_.MeasureTheory Filter
open scoped _root_.Topology NNReal

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [MeasurableSpace W.domain] [MeasurableSpace W.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {ξ : Measure W.domain} {ζ : Measure W.inverseLift.domain}
  {H : P.splitPart} {D : WallSpectrum}

/-- Data for a single parameter curve comparing two original continuations with
opposite products of refined integral operators. -/
structure Calculation (w : WeylLift P Q) (W : WeylLift (P.refinement A) (Q.refinement B))
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup) (υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup)
    [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
    [MeasurableSpace W.domain] [MeasurableSpace W.inverseLift.domain]
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain)
    (ξ : Measure W.domain) (ζ : Measure W.inverseLift.domain) (D : WallSpectrum) (H : P.splitPart) where
  inner : A.ComplexDual
  other : B.ComplexDual
  comparison : RefinementComparison w W σ τ υ inner other
  J : w.Continuation σ μ
  K : w.inverseLift.Continuation (w.act σ) η
  p : ℂ → P.ComplexDual
  line : CommonLine J K H p
  U : ∀ z, W.Operator (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A inner (p z))
  V : ∀ z, W.inverseLift.Operator (W.act (P.refinementCoefficient A τ))
    (W.parameter (P.parabolicRefinementParameter A inner (p z)))
  forward : RefinementIntegralComparison μ ξ (fun z => J.value (p z)) U
  backward : RefinementIntegralComparison η ζ (fun z => K.value (w.parameter (p z))) V
  density : ℂ → ℂ
  pair : DensityPair (P.parabolicRefinementParameter A inner (p 0))
    (W.parameter (P.parabolicRefinementParameter A inner (p 0))) U (fun z => W.returning (V z)) density
  agree : density =ᶠ[𝓝[≠] 0] D.density

namespace Calculation

variable [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [BorelSpace W.domain] [BorelSpace W.inverseLift.domain]
  (C : Calculation w W σ τ υ μ η ξ ζ D H)

set_option maxHeartbeats 1400000 in
theorem lineTests [SFinite μ] [SFinite η] (hw : w.rep ∈ R.maximalCompact)
    (hσ : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hτ : τ.IsUnitary) : LineTests C.J C.K D H C.p := by
  have hb := admissible_act hw ha
  have h := C.comparison.matches_forward hb hτ C.forward (C.p 0)
  have h' := C.comparison.matches_backward hb hτ hw C.backward (C.p 0)
  have hJ := (C.J.curveRegularity hσ C.line.forward).compactCurve (C.p 0) (w.parameter (C.p 0))
  have hK := (w.curveRegularity_returning C.K hσ C.line.backward).compactCurve
    (w.parameter (C.p 0)) (C.p 0)
  refine ⟨C.line, ⟨C.p 0, h.productTests h' hJ hK C.pair.forward C.pair.backward hb ha (t := 0) ?_⟩,
    w.parameter (C.p 0), h'.productTests h hK hJ C.pair.backward C.pair.forward ha hb (t := 0) ?_⟩
  · filter_upwards [C.pair.scalar 0, C.agree] with z hz he
    rw [← he]
    exact hz.1
  · filter_upwards [C.pair.scalar 0, C.agree] with z hz he
    rw [← he]
    exact hz.2

include C in
theorem tests [SFinite μ] [SFinite η] (hw : w.rep ∈ R.maximalCompact)
    (hσ : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hτ : τ.IsUnitary) : HasLineTests w σ μ η D H :=
  ⟨C.J, C.K, C.p, C.lineTests hw hσ ha hτ⟩

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

private theorem sFinite_root (M : RootBases S) (r : ℝ≥0) (b' : WeylLift S Q) (w : WeylLift P Q)
    [MeasurableSpace w.domain] : SFinite (M.rootVolume r b' w) := by
  rw [RootBases.rootVolume]
  infer_instance

set_option maxHeartbeats 1000000 in
theorem normalize {M : RootBases S} {r : ℝ≥0} {a : WeylLift S P} {b' : WeylLift S Q}
    (h : Calculation w W σ τ υ (M.rootVolume r b' w) (M.rootVolume r a w.inverseLift) ξ ζ D H)
    (hr : r ≠ 0) (ha : a.rep = 1) (hb : b'.rep = 1) (hc : M.CartanPaired)
    (hw : w.rep = 1) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hτ : τ.IsUnitary)
    {γ : Module.Dual ℝ P.splitPart} (hd : P.IsTraceDual γ H) (hn : w.inversions.Nonempty)
    (hl : ∀ δ ∈ w.inversions, δ ∈ ℝ ∙ γ) :
    HasNormalization w σ (M.rootVolume r b' w) (M.rootVolume r a w.inverseLift) D H hu := by
  obtain ⟨L,T,j,j',hT⟩ := exists_refinements hw hd hn hl
  have hH : H ≠ 0 := by
    intro he
    obtain ⟨δ, hδ⟩ := hn
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (hl δ hδ)
    have hγ : γ = 0 := by
      ext Y
      rw [← hd Y, he, Submodule.coe_zero]
      simp [traceForm]
    exact hδ.1.1.1 (by rw [← hx, hγ, smul_zero])
  have hadm := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have := sFinite_root M r b' w
  have := sFinite_root M r a w.inverseLift
  exact M.normalize_of_tests r a b' j j' hw hr ha hb hc hu hadm hH hT hd hl
    (h.tests (hw.symm ▸ R.maximalCompact.one_mem) hu hadm hτ)

end Calculation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RefinementComparison
