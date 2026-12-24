import Langlands.Stabilization.Geometric.Descent.DescendantProjection
import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks

/-! # Invariant rows from measure comparisons on rational Jordan pairs -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantTerm

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {X : InvariantTerm.{u,v,w,r} A e} {K : ∀ i, Levels (G.component i).G}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}

/-- The raw coefficient formula with matching orbital measures, evaluated only on
Jordan products of the chosen rational unipotent representatives. -/
def RawComparison (X : InvariantTerm.{u,v,w,r} A e) (K : ∀ i, Levels (G.component i).G)
    (hc : RationalComponentRatioStatement.{u}) (hK : HyperspecialOutside S (K X.i))
    (hs : BoundedOutside S X.s) (M : UnipotentIndices.Ratios X.D X.l hb hS)
    (f : RawInvariant χ S) (a : RawInvariant X.character S) : Prop :=
  ∀ (b : ↥(UnipotentIndices X.H S X.l)) (hp : (X.pairAt hc b).Meets S (K X.i)),
    let p := X.pairOrbit (X.pairAt hc b) hS hK hs hp
    ∃ (m : OrbitalLift.QuotientMeasure p.heightPoint) (c z : ℂˣ),
      p.HasOrbitalRatio A m c ∧ X.R.MatchesMeasure m (M.measure b) z ∧
      f p m = invariantWeight (G.component X.i).reductive S (K X.i) X.s *
        (Nat.card ((X.pairAt hc b).stabilizer S) : ℂ)⁻¹ * (M.rawAt a b / (z : ℂ))

/-- Construct all indexed rows at a fixed lift from the two raw functions, the
measure comparison, projection on the descendant and transport of the pure rows. -/
def DescendantLevels.indexedRows (Y : X.DescendantLevels K)
    (hc : RationalComponentRatioStatement.{u}) (ho : UnipotentOutsideStatement.{u})
    (hK : HyperspecialOutside S (K X.i)) (hs : BoundedOutside S X.s) (ha : AdelicLevels (K X.i))
    (M : UnipotentIndices.Ratios X.D X.l hb hS) (f : RawInvariant χ S) (a : RawInvariant X.character S)
    (hR : RationalUnipotentRatioStatement.{u}) (hζ : X.character.TrivialOnBoundedOutside S)
    (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u}) (hcl : UnipotentClassStatement.{u})
    (hi : X.C.EllipticInputs) (hp : a.ThroughQuotient X.C X.l Y.L)
    (ht : X.d.RowTransport (M.normalize Y.hyperspecial_at hR hζ) (M.rawAt a))
    (hl : ∀ b, X.d.Transportable ((M.normalize Y.hyperspecial_at hR hζ).lift b))
    (hr : X.RawComparison K hc hK hs M f a) : X.IndexedRows K f hc hb hS := by
  let hm := Y.pair_meets hb ho hS ha hc hK hs
  choose m c z hratio hmeasure hraw using fun b => hr b (hm b)
  letI := (UnipotentIndices.finite (Y.reps S).some X.l).fintype
  exact {
    g := Y.g
    level := Y.level
    hyperspecial := Y.hyperspecial_at
    U := Y.reps
    M := M
    N := M.normalize Y.hyperspecial_at hR hζ
    a := M.rawAt a
    projection := Y.projection hb ho hS ha M a hu hcl hi hp
    transport := ht
    localTransport := hl
    row b := ⟨X.pairOrbit (X.pairAt hc b) hS hK hs (hm b), m b, c b, hratio b, f _ (m b)⟩
    block b := X.pairOrbit_block (X.pairAt hc b) hS hK hs (hm b)
    raw b := ⟨rfl, z b, hmeasure b, hraw b⟩
    realized _ := rfl }

end Langlands.Stabilization.Geometric.Descent.InvariantTerm
