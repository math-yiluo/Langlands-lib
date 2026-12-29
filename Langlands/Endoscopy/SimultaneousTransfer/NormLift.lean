import Langlands.Endoscopy.SimultaneousTransfer.NormBranch

/-! # Local inversion of the neutral centralizer norm in matching diagrams -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances
open private LeviDescent.regularOfConj from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H}
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

theorem NormData.model_of_strong_related [CharZero F] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {N : NormData α θ} {δ : rationalPoints H} {p : rationalPoints G}
    (hs : N.Strong δ) (hp : N.Related δ p) : Nonempty (RegularModel α p) := by
  obtain ⟨s, hr, ⟨m⟩⟩ := hs
  obtain ⟨x, hx⟩ := normClass _ _ _ _ N.chart N.weyl _ _ _ hr hp
  exact LeviDescent.regularOfConj m hx

private theorem shift_diagram (p z : rationalPoints G)
    (x t s e : rationalPoints (geometricGroup G))
    (hp : (rationalTwist (geometricTwist α)).conj x (t * e) = up G p)
    (hz : x * up G z * x⁻¹ = s) :
    (rationalTwist (geometricTwist α)).conj x (s * t * e) = up G (z * p) := by
  have h : up G (z * p) = up G z * up G p := by
    rw [baseChangeBasePoint, constantPoint_mul, map_mul]
    rfl
  rw [h, ← hp, ← hz]
  change x⁻¹ * _ * _ = _ * (x⁻¹ * _ * _)
  group

namespace LocalMatching
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)
  (δ : Regular Y.φ) (p : Regular X.α)

/-- A local identification of the two neutral centralizers carrying their translations
of the base pair into matching diagrams with common conjugators. -/
structure NormLift where
  e : OpenPartialHomeomorph (neutralPoints (X.D.model p).i) (neutralPoints (Y.S.projection δ).i)
  one : 1 ∈ e.source
  map_one : e 1 = 1
  common : ∀ u ∈ e.source, ∀ v ∈ e.source,
    A.N.SameConjugators ((e u).val * Y.E.project δ.val) ((e v).val * Y.E.project δ.val)
      (u.val * p.val) (v.val * p.val)

theorem normLift (hp : p.val ∈ A.N.locus Y.E δ) : Nonempty (A.NormLift δ p) := by
  obtain ⟨f, t, x, y, hx, hy, hxy, _, hf, ho, U, hu, h1, hi, _⟩ :=
    A.measures.transfer δ p hp
  let e := OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv f U) hf.continuousOn ho hu
  refine ⟨e, h1, map_one f, ?_⟩
  intro u _ v _
  obtain ⟨s, hs, hs'⟩ := hxy u
  obtain ⟨r, hr, hr'⟩ := hxy v
  refine ⟨x, y, s * t, r * t, ?_, ?_, ?_, ?_⟩
  · rw [map_mul]
    exact shift_diagram _ _ _ _ _ _ hx hs
  · rw [map_mul, map_mul]
    exact shift_diagram _ _ _ _ _ _ hy hs'
  · rw [map_mul]
    exact shift_diagram _ _ _ _ _ _ hx hr
  · rw [map_mul, map_mul]
    exact shift_diagram _ _ _ _ _ _ hy hr'

namespace NormLift
variable {A δ p} (L : A.NormLift δ p)

theorem mem : 1 ∈ L.e.target := L.map_one ▸ L.e.map_source L.one

theorem inverse_one : L.e.symm 1 = 1 := by
  rw [← L.map_one, L.e.left_inv L.one]

theorem translate (v) (hv : v ∈ L.e.target) (w) (hw : w ∈ L.e.target) :
    A.N.SameConjugators (v.val * Y.E.project δ.val) (w.val * Y.E.project δ.val)
      ((L.e.symm v).val * p.val) ((L.e.symm w).val * p.val) := by
  have h := L.common _ (L.e.map_target hv) _ (L.e.map_target hw)
  rwa [L.e.right_inv hv, L.e.right_inv hw] at h

end NormLift
end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
