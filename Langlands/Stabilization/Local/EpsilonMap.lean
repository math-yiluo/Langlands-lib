import Langlands.Stabilization.Local.EpsilonEvaluation

/-! # The nonarchimedean map of the local geometric defect, MW VIII.4.4 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted
open HarmonicAnalysis HarishChandraSchwartz

universe u v w z t r

variable (M : LeviChart.{u,v,w}) (B : Tests.{u,w}) {Y : Type z} [TopologicalSpace Y]
    (p : M.Index → Y) {Z : Type t} [TopologicalSpace Z] (q : B.Index → Z) (X : Set Z)
    (V : Set M.Index) (I IE : Dist M.orb.compact →ₗ[ℂ] Dist B)

/-- Regular orbital values on the chosen strongly regular locus. -/
def values : M.orb.almost.Q →ₗ[ℂ] (V → ℂ) :=
  LinearMap.pi fun i : V => M.orb.almost.eval i.val

/-- Endoscopic minus ordinary weighted orbital values. -/
def regularDefect : B.Q →ₗ[ℂ] (V → ℂ) :=
  LinearMap.pi fun i : V => (IE - I) (M.orb.compact.eval i.val)

/-- Recover the class from its regular values on the domain excluding the
exceptional classes. The construction theorem places the given values in
the image of the injective map `values`. -/
def epsilon : tests00 B q X →ₗ[ℂ] M.orb.almost.Q :=
  (values M V).leftInverse.comp ((regularDefect M B V I IE).comp (tests00 B q X).subtype)

/-- The local inputs for a proper Levi. -/
structure GeometricData where
  param : Parameters M p
  E : Set Y
  support : regularSpan M.orb.compact V ≤ supportedOn M.orb.compact p E
  detects : ∀ y, Detects M.orb.compact (regularNear M.orb.compact p {y}) V
  finite : ∀ y, FiniteDimensional ℂ (LocalTests M.orb.compact (regularNear M.orb.compact p {y}))
  germs : ∀ y, GermData.{u,w,z,t,r} M.orb.compact B p y E q X I IE

/-- A prescribed comparison class away from a compact set of parameters. -/
def Away (θ : B.Q →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  ∀ f ∈ tests00 B q X, ∃ K : Set Y, IsCompact K ∧ ∀ i ∈ V, p i ∉ K →
    (IE - I) (M.orb.compact.eval i) f = M.orb.almost.eval i (θ f)

/-- Representation by the almost compact class, with a linear compact
correction to the comparison map and linear representatives on the group. -/
def Realizes (P : Parameters M p) (θ : B.Q →ₗ[ℂ] M.orb.almost.Q)
    (ε : tests00 B q X →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  (∀ f, ∀ i ∈ V, M.orb.almost.eval i (ε f) = IE (M.orb.compact.eval i) f.val -
    I (M.orb.compact.eval i) f.val) ∧
  (∀ f x, (∀ i ∈ V, M.orb.almost.eval i x = (IE - I) (M.orb.compact.eval i) f.val) → x = ε f) ∧
  (∀ R, P.IsEvaluation R → ∀ f, ∀ δ ∈ supportedOn M.orb.compact p Set.univ,
    R δ (ε f) = IE δ f.val - I δ f.val) ∧
  (∃ c : tests00 B q X →ₗ[ℂ] M.orb.compact.Q, ∀ f, ε f = θ f.val + M.orb.ofCompact (c f)) ∧
  ∃ F : tests00 B q X →ₗ[ℂ] M.height.ac, ∀ f,
    M.orb.almost.classOf (F f) = ε f ∧
    ∃ K : CompactOpenSubgroup M.G, IsBiInvariant K.toSubgroup (F f).val

def EpsilonMapStatement : Prop :=
  LocalDefectStatement.{u,w,z,t,r} → PatchStatement.{u,v,w,z} → DetectionStatement.{u,v,w,z} →
  EvaluationStatement.{u,v,w,z} → EvaluationGermStatement.{u,v,w,z} →
  ∀ (M : LeviChart.{u,v,w}) (B : Tests.{u,w}) {Y : Type z} [TopologicalSpace Y]
    [ZeroDimensionalSpace Y] (p : M.Index → Y) {Z : Type t} [TopologicalSpace Z]
    (q : B.Index → Z) (X : Set Z) (V : Set M.Index) (I IE : Dist M.orb.compact →ₗ[ℂ] Dist B)
    (D : GeometricData.{u,v,w,z,t,r} M B p q X V I IE) (θ : B.Q →ₗ[ℂ] M.orb.almost.Q),
    Away M B p q X V I IE θ → Realizes M B p q X V I IE D.param θ (epsilon M B q X V I IE)

end Langlands.Stabilization.Local.Epsilon
