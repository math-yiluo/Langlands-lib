import Langlands.Stabilization.Geometric.UnramifiedOrbitalMeasure

/-! # Product bases from orbital measures and finite transfer matrices -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent PlaceProjection OrbitalLift
attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {V W S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}

/-- Evaluation on the finite Hecke subspace by a normalized integral
on the centralizer quotient of a representative of the class. -/
structure MeasuredClass (k : ↥(Z.BoundedClasses W)) (L : finiteHecke ζ W →ₗ[ℂ] ℂ) where
  j : G.Indices W
  x : G.ComponentPoints W j
  mem : (⟨j,x⟩ : G.Points W) ∈ k.val
  m : QuotientMeasure x
  scale : ℂˣ
  converges : ∀ f : finiteHecke ζ W, m.Converges (fun y => f.val ⟨j,y⟩)
  integral : ∀ f : finiteHecke ζ W, L f = (scale : ℂ) * m.eval (fun y => f.val ⟨j,y⟩)

namespace UnipotentSeries.RawSource

variable {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {C : CoefficientFamilies.{u,v,w,r} D} {K : ∀ i, Levels (G.component i).G}
    {a : RawInvariant ζ V}

theorem independent (h : RawSource C K a) (hc : ConjugacyMeasureStatement.{u})
    (hw : ∀ v : W, v.val ∉ V)
    (hs : ∀ j, ∀ y g : G.ComponentPoints W j, ∀ z : Z.Points W,
      Z.embedAt W j z * y = g * y * g⁻¹ → ζ.onPlaces W z = 1)
    {U : Submodule ℂ (G.Points W → ℂ)} (ht : finiteHecke ζ W ≤ U)
    (L : ↥(Z.BoundedClasses W) → U →ₗ[ℂ] ℂ)
    (M : ∀ k, MeasuredClass k ((L k).comp (Submodule.inclusion ht))) :
    LinearIndependent ℂ L := by
  cases h with
  | @kernel Q q χ _ _ _ _ _ arch _ _ bounded _ =>
    exact q.independent_of_quotientMeasure hc arch hw bounded hs ht L fun k =>
      ⟨(M k).j, (M k).x, (M k).mem, (M k).m, (M k).scale, (M k).converges, (M k).integral⟩

end UnipotentSeries.RawSource

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}

namespace CoefficientCase.Enlargement

/-- A finite collection of independent transfer rows supported on a
block of ordinary classes containing `k`, with enough rows to span it. -/
structure TransferBlock (Y : A.Enlargement S) (k : A.Z.unramifiedClasses A.V S) where
  ordinary : Finset (A.Z.unramifiedClasses A.V S)
  extended : Finset Y.I.Stable
  mem : k ∈ ordinary
  support : ∀ l ∈ extended, (Y.I.transferRow l).support ⊆ ordinary
  independent : LinearIndependent ℂ (fun l : ↥extended => Y.I.transferRow l.val)
  enough : ordinary.card ≤ extended.card

variable {Y : A.Enlargement S} {k : A.Z.unramifiedClasses A.V S}

namespace TransferBlock

theorem mem_span (B : Y.TransferBlock k) (hi : LinearIndependent ℂ Y.P.orbital) :
    Y.P.orbital k ∈ Submodule.span ℂ (Set.range Y.I.stableOrbital) := by
  let o := fun t : ↥B.ordinary => Y.P.orbital t.val
  let e := fun l : ↥B.extended => Y.I.stableOrbital l.val
  let L := Finsupp.linearCombination ℂ Y.P.orbital
  have law (l : ↥B.extended) : L (Y.I.transferRow l.val) = e l := by
    ext g
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, e, Y.I.transfer_law]
  have he : LinearIndependent ℂ e := by
    refine Fintype.linearIndependent_iff.mpr fun c h => ?_
    refine Fintype.linearIndependent_iff.mp B.independent c ?_
    apply hi
    change L (∑ l : ↥B.extended, c l • Y.I.transferRow l.val) = L 0
    simpa only [map_sum, map_smul, law, map_zero] using h
  have hs : Submodule.span ℂ (Set.range e) ≤ Submodule.span ℂ (Set.range o) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l,rfl⟩
    rw [← law]
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨t,B.support l.val l.property ht⟩,rfl⟩
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range o)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range o)
  have eq := Submodule.eq_of_le_of_finrank_le hs (by
    rw [finrank_span_eq_card he]
    exact (finrank_range_le_card (R := ℂ) o).trans (by simpa using B.enough))
  have hm : Y.P.orbital k ∈ Submodule.span ℂ (Set.range o) :=
    Submodule.subset_span ⟨⟨k,B.mem⟩,rfl⟩
  rw [← eq] at hm
  refine Submodule.span_mono (s := Set.range e) ?_ hm
  rintro _ ⟨l,rfl⟩
  exact ⟨l.val,rfl⟩

end TransferBlock

end CoefficientCase.Enlargement

namespace CoefficientSystem.Resolved.RawFamilies

variable {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    (H : X.RawFamilies) (ha : A ∈ X.cases) {Y : A.Enlargement S}

include H ha in
theorem productBasis (hc : ConjugacyMeasureStatement.{u})
    (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (M : ∀ k, MeasuredClass k ((Y.P.orbital k).comp (Submodule.inclusion ht)))
    (B : ∀ k, Y.TransferBlock k) (hm : Y.atLevel ∈ X.cases)
    (hp : ∀ b k, Y.I.product b k ∈ Y.D.Γell → b ∈ A.D.Γell)
    (ho : Y.OrdinaryProducts)
    (hr : A.G.toMultipleGroup.IsQuasiSplit → Nonempty Y.RegularProducts) :
    X.ProductBasis Y := by
  have hi := (H.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer ht Y.P.orbital M
  exact ⟨hm, hp, ho, hi, fun k => (B k).mem_span hi, hr⟩

end CoefficientSystem.Resolved.RawFamilies

end Langlands.Stabilization.Geometric
