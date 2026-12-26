import Langlands.Stabilization.Geometric.Descent.UnipotentSliceProjection
import Langlands.Stabilization.Geometric.UnipotentComponentMeasures

/-! # Orbital measures on prescribed pure representatives -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent
attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)}

namespace UnipotentSeries.RawSource

variable {Z : GlobalCentralTorus H} {ζ : Z.Character} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ S U} {C : CoefficientFamilies.{u,v,w,r} D}
    {L : ∀ i, Levels (H.component i).G} {a : RawInvariant ζ S}
    (ha : RawSource C L a) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (H.rationalUnipotentLabels {v}).Finite)

include ha hp hf

/-- Obtain a measured lift on the prescribed pure representative of a
unipotent label, starting from any representative supplied by projection. -/
theorem pure_measure (hcl : UnipotentClassStatement.{u}) (hR : RationalUnipotentRatioStatement.{u})
    (y : RationalOrbit ζ S) (hy : D.orbital y.orbitalClass ∈ D.Γunip) (hs : y.s = 1) :
    ∃ m r, y.HasOrbitalRatio D m r := by
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    have h := hcl D L good y hy
    have p := (hp L arch good levels (fun v _ => hf (Sum.inr v)) q D a C).1 _ hy
    obtain ⟨b, he, m, r, hm⟩ := (p.mp (projection _ ⟨h.2.1, hy⟩ h.2.2.1)).1 h.2.1
    have hb : D.orbital b.orbitalClass ∈ D.Γunip := he.symm ▸ hy
    have hc := ((hcl D L good b hb).2.2.2.2.2.2.1 y hy).mp he
    obtain ⟨_, x, hx, ⟨n, hn⟩, hr⟩ := hR D b (good b.i) bounded hb m
    have hn' := ((hr n hn).2 r).mp hm
    unfold RationalOrbit.unipotentFactorClass at hc
    rw [hs, inv_one, one_mul, ← hx] at hc
    obtain ⟨m', hm'⟩ := hn'.of_class_eq (i := b.i) (j := y.i) (y := y.heightPoint) hc
      y.represents_heightPoint
    exact ⟨m', r, hm'⟩

/-- Simultaneous choices on one component, without an auxiliary indexing of the full series. -/
def ratios (hcl : UnipotentClassStatement.{u}) (hR : RationalUnipotentRatioStatement.{u})
    (l : H.Index) (hb : UnipotentBoundedStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) :
    UnipotentIndices.Ratios D l hb hS := by
  choose m r hr using fun b : ↥(UnipotentIndices H S l) =>
    ha.pure_measure hp hf hcl hR (UnipotentIndices.orbit b ζ hb hS)
      (D.ΓunipAt_subset _ (UnipotentIndices.orbital_mem b hb hS D)) rfl
  exact ⟨m, r, hr⟩

/-- The product of raw value and ratio depends only on the unipotent label. -/
theorem product_eq (hc : C.EllipticInputs) {y z : RationalOrbit ζ S}
    (hy : D.orbital y.orbitalClass ∈ D.Γunip) (he : D.orbital z.orbitalClass = D.orbital y.orbitalClass)
    {m : OrbitalLift.QuotientMeasure y.heightPoint} {n : OrbitalLift.QuotientMeasure z.heightPoint}
    {s t : ℂˣ} (hm : y.HasOrbitalRatio D m s) (hn : z.HasOrbitalRatio D n t) :
    a y m * (s : ℂ) = a z n * (t : ℂ) := by
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    have h := hp L arch good levels (fun v _ => hf (Sum.inr v)) q D a C
    have ht := ((h.1 _ hy).mp ((h.2 hc projection).1 _ hy)).2.2
    exact (ht _ rfl _ _ hm).symm.trans (ht _ he _ _ hn)

end UnipotentSeries.RawSource
end Langlands.Stabilization.Geometric
