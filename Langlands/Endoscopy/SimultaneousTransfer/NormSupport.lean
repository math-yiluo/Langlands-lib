import Langlands.Endoscopy.SimultaneousTransfer.MatchedInterior
import Langlands.Endoscopy.SimultaneousTransfer.LeviAlignment
import Langlands.Endoscopy.SimultaneousTransfer.SingleTransfer

/-! # Compact control of projected geometric classes in the norm correspondence -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- Compact source sets have matches represented in a compact part of the
ambient target, up to geometric conjugation. The compact sets may contain
singular points. -/
def BoundedNorm : Prop :=
  ∀ S : Set (rationalPoints X.G), IsCompact S → ∃ K : Set (rationalPoints Y.H), IsCompact K ∧
    ∀ p ∈ S, ∀ x, A.N.Strong x → A.N.Related x p → ∃ y ∈ K, geometricConjugate Y.θ x y

/-- Nonvanishing requires a rational norm pair meeting the actual nonzero set. -/
theorem supported_match (f : SchwartzBruhat (rationalPoints X.G)) (d : A.N.rows Y.E)
    (hd : A.rows.row d f ≠ 0) : ∃ p, f p ≠ 0 ∧ A.N.Related (Y.E.project d.val.val) p := by
  by_contra hn
  apply hd
  apply A.row_zero
  intro i hi
  have hz : weightedOrbit (rationalTwist X.α) i.val (X.D.le i) X.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext t
      induction t using Quotient.inductionOn with
      | _ a =>
        rw [descend_mk]
        have he : f ((rationalTwist X.α).conj a i.val) = 0 := by
          by_contra h
          exact hn ⟨_, h, NormData.Related.source_of_conj hi.2.2 (TwistedSpace.conj_inv_conj _ _ _)⟩
        rw [he, mul_zero]
        rfl
    · rfl
  change sqrtDiscriminant X.α i.val * orbital (rationalTwist X.α) i.val
    (X.D.le i) (X.D.neutral i) X.D.ω f = 0
  simp [orbital, hz]

variable [CharZero F]
local notation "K" => AlgebraicClosure F
local notation "up" => rationalExtend F (AlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

/-- On strong rows, all rational points of the geometric class downstairs
occur in the projection of the geometric class of the chosen lift. -/
theorem mem_projectedClass (d : A.N.rows Y.E) (y : rationalPoints Y.H) :
    y ∈ Y.projectedClass d.val ↔ geometricConjugate Y.θ (Y.E.project d.val.val) y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact Y.E.geometric_project hz
  intro hy
  have : IsAffineHom Y.J.X.hom := Y.E.upstairs.isConnectedReductive.isAffineHom
  obtain ⟨m⟩ := A.N.target_regular Y.E.downstairs.isConnectedReductive d.property
  have : IsCommMonObj m.Z.X := m.commutative
  obtain ⟨a, ha⟩ := (StableRepresentatives.geometricConjugate_iff _ _ _).mp hy
  obtain ⟨b, hb⟩ := Y.E.projectBar_surjective a
  have hg : ∀ τ : K ≃ₐ[F] K, gal Y.J τ ((StableRepresentatives.twistK Y.φ).conj b (up Y.J d.val.val)) =
      (StableRepresentatives.twistK Y.φ).conj b (up Y.J d.val.val) := by
    intro τ
    apply gal_fix_of
    apply Y.E.fixes_of_project_fixes _ d.val.property.some.semisimple m.i m.represents
    rw [map_mul, map_inv, map_gal, hb]
    exact StableRepresentatives.conj_mul_inv_gal _ ha τ
  obtain ⟨r, hr⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K _ hg
  refine ⟨r, (StableRepresentatives.geometricConjugate_iff _ _ _).mpr ⟨b, hr.symm⟩, ?_⟩
  apply StableRepresentatives.ext_injective
  rw [GaloisPointComparison.rationalExtend_map F K Y.E.π r, hr, Y.E.projBar_conj, hb, ha]

variable {A}

theorem BoundedNorm.support (h : A.BoundedNorm) (f : X.tests.Test) :
    ∃ L : Set (rationalPoints Y.H), IsCompact L ∧ L ⊆ closure A.matchedLocus ∧
      ∀ d : A.N.rows Y.E, A.rows.row d f ≠ 0 → ∃ y ∈ L, y ∈ Y.projectedClass d.val := by
  let g : SchwartzBruhat (rationalPoints X.G) := f
  obtain ⟨L, hl, hb⟩ := h _ g.hasCompactSupport
  refine ⟨L ∩ closure A.matchedLocus, hl.inter_right isClosed_closure, Set.inter_subset_right, ?_⟩
  intro d hd
  obtain ⟨p, hp, hr⟩ := A.supported_match g d hd
  obtain ⟨y, hy, he⟩ := hb p (subset_tsupport _ hp) _ d.property hr
  have hm : Y.E.project d.val.val ∈ A.matchedLocus :=
    ⟨⟨p, A.N.model_of_strong_related d.property hr⟩, hr⟩
  exact ⟨y, ⟨hy, subset_closure (A.matched_geometric hm he)⟩, (A.mem_projectedClass d y).mpr he⟩

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
