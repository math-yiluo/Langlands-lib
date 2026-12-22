import Langlands.Endoscopy.GeometricTransfer.ArchInduction
import Langlands.Endoscopy.GeometricTransfer.ArchSupport

/-! # Levi restriction from ambient-regular evaluations on raw tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped Topology CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w
namespace ArchOrbital
open ArchIntegrals

variable {A B : ArchOrbital.{u,u,u}} {P : Type v} {Q : Type w}
  [TopologicalSpace P] [TopologicalSpace Q]

/-- Input on test functions for forming restriction to a Levi quotient. -/
structure RawRestriction (p : Parameter A P) (q : Parameter B Q)
    [TopologicalSpace B.tests.Index] where
  raw : A.tests.Test →L[ℂ] B.tests.Test
  up : Q → P
  continuous_up : Continuous up
  regular : Set B.tests.Index
  dense : Dense regular
  continuous_index : Continuous q.index
  continuous_eval : ∀ g, Continuous (fun j => B.tests.orbital j g)
  formula : ∀ j ∈ regular, ∃ i, p.index i = up (q.index j) ∧
    ∃ c : ℂ, ∀ f, B.tests.orbital j (raw f) = c * A.tests.orbital i f

namespace RawRestriction
variable {p : Parameter A P} {q : Parameter B Q} [TopologicalSpace B.tests.Index]
  (R : RawRestriction p q)

theorem kernel : A.tests.kernel ≤ B.tests.kernel.comap R.raw.toLinearMap := by
  intro f hf
  have hz : R.regular ⊆ {j | B.tests.orbital j (R.raw f) = 0} := by
    intro j hj
    obtain ⟨i, _, c, hc⟩ := R.formula j hj
    change B.tests.orbital j (R.raw f) = 0
    rw [hc, show A.tests.orbital i f = 0 from (Submodule.mem_iInf _).mp hf i, mul_zero]
  exact (Submodule.mem_iInf _).mpr fun j =>
    closure_minimal hz (isClosed_eq (R.continuous_eval _) continuous_const) (R.dense j)

/-- Continuous restriction of invariant or stable tests. -/
def descend : A.Q →L[ℂ] B.Q :=
  A.tests.kernel.liftQL (B.proj.comp R.raw) (by
    intro f hf
    exact (Submodule.Quotient.mk_eq_zero _).mpr (R.kernel hf))

@[simp] theorem descend_proj (f : A.tests.Test) : R.descend (A.proj f) = B.proj (R.raw f) := rfl

theorem detects (Y : Set Q) : Detects B.tests (near q.index Y) R.regular := by
  intro x hx
  obtain ⟨g, rfl⟩ := B.proj_surjective x
  obtain ⟨L, hL, hLU⟩ := mem_comap.mp hx
  obtain ⟨O, hO, hOs, hOL⟩ := mem_nhdsSet_iff_exists.mp hL
  have hz : (q.index ⁻¹' O) ∩ R.regular ⊆ {j | B.tests.orbital j g = 0} :=
    fun _ hj => hLU (hOL hj.1) hj.2
  exact mem_comap.mpr ⟨O, hO.mem_nhdsSet.mpr hOs,
    (R.dense.open_subset_closure_inter (hO.preimage R.continuous_index)).trans
      (closure_minimal hz (isClosed_eq (R.continuous_eval g) continuous_const))⟩

/-- The data for local restriction and measured induction obtained from raw tests. -/
def restriction : Restriction p q where
  map := R.descend
  up := R.up
  continuous_up := R.continuous_up
  regular := R.regular
  detects Y _ := R.detects Y
  eval j hj := by
    obtain ⟨i, hi, c, hc⟩ := R.formula j hj
    refine ⟨i, hi, c, fun f => ?_⟩
    obtain ⟨f, rfl⟩ := A.proj_surjective f
    exact hc f

theorem induce_raw {X : Set P} {Y : Set Q} (hX : X.Finite) (hY : Y.Finite)
    (h : MapsTo R.up Y X) {D : Submodule ℂ (A.Q →L[ℂ] ℂ)} {E : Submodule ℂ (B.Q →L[ℂ] ℂ)}
    (hD : D = A.supported (p.point ⁻¹' X)) (hE : E = B.supported (q.point ⁻¹' Y))
    (d : E) (f : A.tests.Test) :
    (R.restriction.induceOver hX hY h hD hE d).val (A.proj f) = d.val (B.proj (R.raw f)) := rfl

end RawRestriction
end ArchOrbital

namespace ArchIntegrals
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

section Source
variable [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)
  (τ : rationalPoints G → P) (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, P) ∞ τ)
  (hi : ∀ (p : Regular α) x, τ ((rationalTwist α).conj x p.val) = τ p.val)

/-- Smooth invariant parameter on the source orbital quotient. -/
def sourceParameter : ArchOrbital.Parameter (invariant D M V h) P where
  point := τ
  index p := τ p.val
  cut X hX := invariant_cutoffs D M V h τ hs hi X hX.isClosed

theorem sourceParameter_over {X : Set P} {O : Set (rationalPoints G)}
    (R : OrbitRepresentatives α O) (hj : JordanParameter α τ)
    (ho : ∀ s, TwistedSemisimple α s → (s ∈ O ↔ τ s ∈ X)) :
    sourceOver D M V h O = (invariant D M V h).supported
      ((sourceParameter D M V h τ hs hi).point ⁻¹' X) := by
  rw [sourceOver_eq D M V h R]
  exact congrArg (invariant D M V h).supported (hj.preimage ho).symm

end Source

section Stable
variable [IsAffineHom H.X.hom] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)
  (τ : rationalPoints H → P) (hc : Continuous τ)
  (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, P) ∞ (τ ∘ E.project))
  (hi : ∀ (p : Regular φ) x, τ ((rationalTwist θ).conj x (E.project p.val)) = τ (E.project p.val))
  (hg : ∀ p q : Regular φ, geometricConjugate φ p.val q.val → τ (E.project q.val) = τ (E.project p.val))

/-- Smooth stable parameter on the auxiliary quotient, pulled back from downstairs. -/
def stableParameter : ArchOrbital.Parameter (stableSpace S W k T) P where
  point := τ ∘ E.project
  index p := τ (E.project p.val)
  cut X hX := stable_cutoffs S W k T τ hc hs hi hg X hX.isClosed

theorem stableParameter_over {X : Set P} {O : Set (rationalPoints H)}
    (hj : JordanParameter θ τ) (ho : ∀ s, TwistedSemisimple θ s → (s ∈ O ↔ τ s ∈ X)) :
    stableOver S W k T O = (stableSpace S W k T).supported
      ((stableParameter S W k T τ hc hs hi hg).point ⁻¹' X) := by
  rw [stableOver, ← hj.preimage ho]
  rfl

end Stable
end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
