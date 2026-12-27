import Langlands.Endoscopy.Weighted.DiagramSignedRows

/-! # Transport of the fixed torus tests along a root datum isomorphism -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramFixedLattice
open Nonstandard DiagramAmbientRegular
open scoped Classical

variable {D M G : BasedDatum.{0,0,0}} (X : DiagramFixedLattice D M G)
  (H : BasedDatum.{0,0,0}) (e : RootPairing.Equiv G.datum H.datum)

/-- Change fixed torus coordinates, retaining the quotient and its original action. -/
def reindex : DiagramFixedLattice D M H where
  θ := X.θ
  based := X.based
  n := X.n
  π := X.π
  quotient := X.quotient
  g := X.g.comp e.coweightEquiv.toLinearMap
  inj := X.inj.comp e.coweightEquiv.injective
  fixed x := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.coweightEquiv.surjective)]
    exact X.fixed x

variable {H}

theorem half_reindex (α : D.I) :
    DiagramHasHalfRoot (X.reindex H e).toral α ↔ DiagramHasHalfRoot X.toral α := by
  apply exists_congr
  intro β
  exact (e.coweightEquiv.surjective.forall
    (p := fun y => D.datum.root' α (X.g y) = 2 * D.datum.root' β (X.g y))).symm

/-- The restricted orbit in the new coordinates. -/
def transport (o : DiagramRootOrbit X.toral) : DiagramRootOrbit (X.reindex H e).toral where
  α := o.α
  indivisible h := o.indivisible ((X.half_reindex e o.α).mp h)
  χ := o.χ
  norm := o.norm
  period β h := o.period β fun y => by
    obtain ⟨z, rfl⟩ := e.coweightEquiv.surjective y
    exact h z

theorem transport_surjective : Function.Surjective (X.transport e) := by
  intro o
  refine ⟨⟨o.α, fun h => o.indivisible ((X.half_reindex e o.α).mpr h), o.χ, o.norm, ?_⟩, rfl⟩
  exact fun β h => o.period β (fun z => h (e.coweightEquiv z))

theorem multipliable_transport (o : DiagramRootOrbit X.toral) :
    (X.transport e o).Multipliable ↔ o.Multipliable := by
  apply exists_congr
  intro β
  constructor
  · intro h y
    obtain ⟨z, rfl⟩ := e.coweightEquiv.surjective y
    exact h z
  · exact fun h z => h (e.coweightEquiv z)

variable {K : Type} [Field K] {ε : M.X →+ Additive Kˣ} {s : D.Y →+ Additive ℂˣ}

theorem firstPairs_reindex : (X.reindex H e).FirstPairs ε s ↔ X.FirstPairs ε s := by
  unfold FirstPairs
  apply iff_of_eq
  congr 1
  apply Set.ext
  intro p
  simp only [Set.mem_ofPred_eq]
  rw [(X.transport_surjective e).exists]
  apply exists_congr
  intro o
  simp only [DiagramRootOrbit.First, X.multipliable_transport e]
  rfl

/-- A root range specified by restricted ambient roots has the same
description in the new torus coordinates. -/
theorem range_reindex (g : G.Y →ₗ[ℤ] D.Y) (A : Set D.I)
    (h : Set.range G.datum.root' = (fun α => (D.datum.root' α).comp g) '' A) :
    Set.range H.datum.root' =
      (fun α => (D.datum.root' α).comp (g.comp e.coweightEquiv.toLinearMap)) '' A := by
  have he (i : G.I) (y : H.Y) :
      H.datum.root' (e.indexEquiv i) y = G.datum.root' i (e.coweightEquiv y) := by
    simpa using e.root'_coweightEquiv i (e.coweightEquiv y)
  apply Set.Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    have hi : G.datum.root' i ∈ (fun α => (D.datum.root' α).comp g) '' A := by
      rw [← h]
      exact ⟨i, rfl⟩
    obtain ⟨α, ha, hα⟩ := hi
    refine ⟨α, ha, ?_⟩
    ext y
    exact (LinearMap.congr_fun hα (e.coweightEquiv y)).trans (he i y).symm
  · rintro _ ⟨α, ha, rfl⟩
    have ha' : (D.datum.root' α).comp g ∈ Set.range G.datum.root' := by
      rw [h]
      exact ⟨α, ha, rfl⟩
    obtain ⟨i, hi⟩ := ha'
    refine ⟨e.indexEquiv i, ?_⟩
    ext y
    exact (he i y).trans (LinearMap.congr_fun hi (e.coweightEquiv y))

end Langlands.Endoscopy.Weighted.DiagramFixedLattice
