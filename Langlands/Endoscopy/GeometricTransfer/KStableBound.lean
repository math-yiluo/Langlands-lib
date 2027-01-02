import Langlands.Endoscopy.GeometricTransfer.ArchTranspose
import Langlands.Endoscopy.GeometricTransfer.KSourceGluing

/-! # Compact control of source parameters by stable test functions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace RealStable
variable (Y : RealStable) (P : Type*) [TopologicalSpace P]

/-- A continuous parameter downstairs, constant on the orbits entering
one stable sum on the auxiliary space. -/
structure StableParameterMap where
  value : Y.points → P
  continuous : Continuous value
  invariant : ∀ (p : Regular Y.φ) x, value ((rationalTwist Y.θ).conj x (Y.E.project p.val)) =
    value (Y.E.project p.val)
  stable : ∀ p q : Regular Y.φ, geometricConjugate Y.φ p.val q.val →
    value (Y.E.project q.val) = value (Y.E.project p.val)

namespace StableParameterMap
variable {Y P} (σ : Y.StableParameterMap P)

def index (p : Regular Y.φ) : P := σ.value (Y.E.project p.val)

theorem bound (y : Y.SI) : ∃ s : Set P, IsCompact s ∧
    ∀ p : Regular Y.φ, Y.orbital.tests.eval p y ≠ 0 → σ.index p ∈ s := by
  obtain ⟨g, rfl⟩ := Y.orbital.proj_surjective y
  change (aux Y.S Y.W).tests at g
  refine ⟨_, (aux_compactImage Y.S Y.W g).image σ.continuous, ?_⟩
  intro p hn
  by_contra hout
  apply hn
  change ArchIntegrals.stable Y.S Y.W Y.k Y.T p g = 0
  rw [ArchIntegrals.stable, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q hq => individual_zero Y.S Y.W Y.k q g fun x => ?_
  by_contra hx
  apply hout
  refine ⟨_, ⟨_, subset_tsupport _ hx, rfl⟩, ?_⟩
  rw [Y.E.project_conj, σ.invariant q, σ.stable p q ((Y.T p).stable q hq)]
  rfl

end StableParameterMap
end RealStable

namespace KOrbital.Component
variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  (c : Component α) (Y : RealStable) (r : c.Rows Y.E)
  (P Q : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Norm parameters in the analytic chart of this component. -/
abbrev NormParameters :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  Parameters r.N Y.E c.V Y.W P Q

variable {c Y r P Q}

def targetParameter (A : c.NormParameters Y r P Q) : Y.StableParameterMap P := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  exact ⟨A.norm ∘ A.tgt, A.continuous_norm.comp A.continuous_tgt,
    fun p x => congrArg A.norm (A.invariant_tgt p x),
    fun p q h => congrArg A.norm (A.stable_tgt p q h)⟩

def sourceParameter (A : c.NormParameters Y r P Q) : rationalPoints G → P :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  A.src

theorem norm_transversal (A : c.NormParameters Y r P Q) (δ : c.regular r) (p : Regular α)
    (hp : p ∈ transversal Y c r δ) :
    sourceParameter A p.val = (targetParameter A).index δ.val := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  exact A.norm_locus δ.val p ((r.R δ).classes.mem ⟨p, hp⟩)

end KOrbital.Component

namespace KDiagram
open KOrbital
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  (R : ∀ e i, (C i).Rows (Z.upper e).E)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (τ : SmoothInvariant C P)

/-- Different components may use different maps on the same target datum. -/
def RowParameters : Prop := ∀ e i, ∃ σ : (Z.upper e).StableParameterMap P,
  ∀ δ : (C i).regular (R e i), ∀ p ∈ Component.transversal (Z.upper e) (C i) (R e i) δ,
    τ.index ⟨i, p⟩ = σ.index δ.val

theorem rowParameters_of_norms (h : ∀ e i, ∃ (Q : Type) (_ : NormedAddCommGroup Q)
    (_ : NormedSpace ℝ Q) (A : (C i).NormParameters (Z.upper e) (R e i) P Q),
    ∀ p, τ.value ⟨i, p⟩ = Component.sourceParameter A p) : RowParameters R τ := by
  intro e i
  obtain ⟨Q, n, v, A, ha⟩ := h e i
  let _ := n
  let _ := v
  exact ⟨Component.targetParameter A, fun δ p hp => (ha p.val).trans
    (Component.norm_transversal A δ p hp)⟩

variable {R τ}

theorem RowParameters.bound (H : RowParameters R τ) (y : Z.diagram.Elliptic) :
    ∃ s : Set P, IsCompact s ∧ ∀ δ : Z.RegularRow R, Z.diagram.regularEval (Z.rows R) δ y ≠ 0 →
      ∀ p, Z.inRow R δ p → τ.index p ∈ s := by
  let _ := K.family.finite
  let _ := Z.finiteE
  choose σ hσ using H
  choose s hs hv using fun e i => (σ e i).bound (y e)
  refine ⟨⋃ e, ⋃ i, s e i, isCompact_iUnion fun e => isCompact_iUnion (hs e), ?_⟩
  rintro ⟨e, δ⟩ h ⟨i, p⟩ hp
  exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨i, (hσ e i ⟨δ.val, δ.property i⟩ p hp).symm ▸
    hv e i δ.val h⟩⟩

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
