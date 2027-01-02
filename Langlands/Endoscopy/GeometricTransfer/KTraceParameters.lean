import Langlands.Endoscopy.GeometricTransfer.KStableBound
import Langlands.Endoscopy.GeometricTransfer.ArchNormParameters

/-! # Smooth trace coordinates for the real K-space rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Langlands.GroupScheme
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean GeometricNorm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace KOrbital
variable {K : MW.KSpace} (C : Data K)
attribute [local instance] indexFintype

/-- Choose a determining family of twisted traces independently on each component. -/
def traces (K : MW.KSpace) (i : K.family.Index) : TwistedTrace.Coordinates (K.θ i) :=
  TwistedTrace.coordinates (K.family.component i).reductive (K.θ i)

abbrev TraceSpace (K : MW.KSpace) := ∀ i : K.family.Index, ℝ × (Fin (traces K i).size → ℂ)

/-- The extra real entry identifies the component even when all traces vanish. -/
def traceEntry (i : K.family.Index) (z : Fin (traces K i).size → ℂ) : TraceSpace K := by
  classical
  exact ContinuousLinearMap.single ℝ (fun j => ℝ × (Fin (traces K j).size → ℂ)) i (1, z)

theorem traceEntry_smooth (i : K.family.Index) : ContDiff ℝ ∞ (traceEntry (K := K) i) := by
  classical
  exact (ContinuousLinearMap.single ℝ (fun j => ℝ × (Fin (traces K j).size → ℂ)) i).contDiff.comp
    (contDiff_const.prodMk contDiff_id)

def traceInvariant : SmoothInvariant C (TraceSpace K) where
  value p := traceEntry p.1 ((traces K p.1).complexValue (TwistedTrace.embedding ℝ) p.2)
  smooth i := by
    let _ := (C i).affine
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    let _ := (C i).lie
    exact (traceEntry_smooth (K := K) i).contMDiff.comp
      ((traces K i).smooth (TwistedTrace.embedding ℝ) (C i).V (MonoidHom.id _) continuous_id)
  constant i p g := by
    let _ := (C i).affineHom
    exact congrArg (traceEntry (K := K) i)
      ((traces K i).complexValue_geometric (TwistedTrace.embedding ℝ)
        ((StableRepresentatives.geometricConjugate_iff _ _ _).mpr
          ⟨_, (StableRepresentatives.conj_ext _ _ _).symm⟩))

theorem trace_component {p q : K.points}
    (h : (traceInvariant C).value p = (traceInvariant C).value q) : p.1 = q.1 := by
  classical
  by_contra hn
  have he := congrArg (fun z : TraceSpace K => (z p.1).1) h
  simp [traceInvariant, traceEntry, hn] at he

theorem trace_eq_iff (i : K.family.Index) (ha : FiniteGeometricOuterOrder (K.θ i))
    (x y : rationalPoints (K.family.component i).G) :
    (traceInvariant C).value ⟨i, x⟩ = (traceInvariant C).value ⟨i, y⟩ ↔
      geometricConjugate (K.θ i) (jordanBase (K.family.component i).reductive (K.θ i) x)
        (jordanBase (K.family.component i).reductive (K.θ i) y) := by
  classical
  rw [← (traces K i).eq_iff_jordan (K.family.component i).reductive ha,
    ← (traces K i).complexValue_eq (TwistedTrace.embedding ℝ)]
  refine ⟨fun h => ?_, congrArg (traceEntry (K := K) i)⟩
  simpa [traceInvariant, traceEntry] using congrArg (fun z : TraceSpace K => (z i).2) h

end KOrbital

namespace KDiagram
open KOrbital
attribute [local instance] indexFintype
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} (R : ∀ e i, (C i).Rows (Z.upper e).E)

/-- Each component uses the geometric norm of its own chart on the target. -/
theorem trace_rowParameters (hH : ∀ e, IsConnectedReductive (Z.upper e).H)
    (hθ : ∀ e, FiniteGeometricOuterOrder (Z.upper e).θ) : RowParameters R (traceInvariant C) := by
  intro e i
  let _ := (C i).affineHom
  let Y := Z.upper e
  have := (hH e).baseChange_toAlgebraicClosure.smooth
  obtain ⟨n, σ, hσ⟩ := affineLinearEmbeddingStatement _ (geometricGroup Y.H)
    inferInstance inferInstance
  let A := TwistedTrace.coordinates (hH e) Y.θ
  let b := TwistedTrace.embedding ℝ
  let N := (R e i).N
  let f := normMap (traces K i) b N A σ (hθ e) hσ
  let g := traceEntry (K := K) i ∘ f
  refine ⟨⟨g ∘ targetValue b N A σ,
    ((traceEntry_smooth i).continuous.comp f.continuous).comp (continuous_targetValue b N A σ),
    fun p x => congrArg g (targetValue_geometric b N A σ
      ((StableRepresentatives.geometricConjugate_iff _ _ _).mpr
        ⟨_, (StableRepresentatives.conj_ext _ _ _).symm⟩)),
    fun p q h => congrArg g (targetValue_geometric b N A σ (Y.E.geometric_project h))⟩, ?_⟩
  intro δ p hp
  have hm := ((R e i).R δ).classes.mem ⟨p, hp⟩
  exact congrArg (traceEntry (K := K) i) (((traces K i).atGeometric_rational b p.val).symm.trans
    (norm_related (traces K i) b N A σ (hθ e) hσ hm.2.2).symm)

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
