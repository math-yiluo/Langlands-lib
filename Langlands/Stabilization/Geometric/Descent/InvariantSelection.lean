import Langlands.Stabilization.Geometric.Descent.InvariantTerm
import Langlands.Stabilization.Geometric.Descent.PairLevels

/-! # Selection of rational rows above one semisimple class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantTerm

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    (X : InvariantTerm.{u,v,w,r} A e) (K : ∀ i, Levels (G.component i).G)

/-- Raw unipotent rows on the global descendant with their rational Jordan products
and the corresponding ambient orbital measures. -/
structure Rows where
  B : Type u
  [finite : Fintype B]
  P : X.D.UnipotentLifts B
  N : NormalizedRows P (X.H.indices S X.l)
  distinct : N.Distinct
  a : B → ℂ
  projection : RowProjection P X.C a (X.H.indices S X.l)
  transport : X.d.RowTransport N a
  localTransport : ∀ b, X.d.Transportable (N.lift b)
  g : AdelicGroupPoints F (G.component X.i).G
  level : g ∈ CentralQuotient.levelLifts (q.map X.i) S (K X.i) X.image
  u : B → (X.H.component X.l).points
  normalized : ∀ b, (⟨X.l, u b⟩ : Σ j, (X.H.component j).points) =
    ⟨(P.rep b).i, (P.rep b).s⁻¹ * (P.rep b).x⟩
  meets : ∀ b, ∃ a, ConjugatesOutside S (X.E.levels (K X.i) g) (u b) a
  pair : B → RationalPair G X.i X.s
  product : ∀ b, (pair b).element = X.s * rationalPoints.map X.E.inclusion (u b)
  row : B → InvariantRow A
  block : ∀ b, (row b).label.1 = e.1
  raw : ∀ b, (row b).Descends K X.R P a b (pair b)

namespace Rows

attribute [instance] finite

variable {X K} (W : X.Rows K)

theorem point (b : W.B) : (W.pair b).unipotentAt S = X.d.inclusion (W.N.lift b).point.val :=
  X.E.pair_point X.localizes W.N b (W.u b) (W.pair b) (W.normalized b) (W.product b)

theorem descent (b : W.B) : ((W.row b).label = e ↔
    (W.N.lift b).label ∈ X.d.invariantOrbit X.D X.coordinate) ∧
    (W.row b).mass K = (W.pair b).rawMass S q.kernel (K X.i) (W.a b) (W.P.ratio b) :=
  (W.row b).descent K X.R W.P W.a b W.N X.compatible X.jordan X.basis (W.block b) (W.raw b)

/-- The central-unit orbits of rows with the specified ambient label whose
entire rational element satisfies the outside-level test. -/
structure Selection (L : Finset W.B) : Prop where
  mem : ∀ b ∈ L, (W.row b).label = e ∧ (W.pair b).Meets S (K X.i)
  unique : ∀ b ∈ L, ∀ m ∈ L, ∀ z ∈ centralUnits S (q.kernel.embed X.i) (K X.i),
    (W.pair b).Equivalent S q.kernel z (W.pair m) → b = m
  covers : ∀ b, (W.row b).label = e → (W.pair b).Meets S (K X.i) →
    ∃ m ∈ L, ∃ z ∈ centralUnits S (q.kernel.embed X.i) (K X.i),
      (W.pair m).Equivalent S q.kernel z (W.pair b)

variable (hc : RationalComponentRatioStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S (K X.i)) (hs : BoundedOutside S X.s)

include hc hS hK hs in
theorem pair_meets (b : W.B) : (W.pair b).Meets S (K X.i) := by
  have hg := W.level
  unfold image at hg
  rw [(q.toCentralExtension.componentQuotient X.i).levelLifts_eq hS hK hs] at hg
  exact X.E.pair_meets hc hg.2 _ _ (W.product b) (W.meets b)

include hc hS hK hs in
theorem selection_iff (L : Finset W.B) : W.Selection L ↔
    X.d.PairRepresentatives W.N W.pair (K X.i) X.coordinate L := by
  have hm := W.pair_meets hc hS hK hs
  constructor
  · intro h
    exact ⟨W.point, fun b hb => (W.descent b).1.mp (h.mem b hb).1, h.unique,
      fun b hb => h.covers b ((W.descent b).1.mpr hb) (hm b)⟩
  · intro h
    exact ⟨fun b hb => ⟨(W.descent b).1.mpr (h.mem b hb), hm b⟩, h.unique,
      fun b hb _ => h.covers b ((W.descent b).1.mp hb)⟩

include hc hS hK hs in
theorem exists_selection : ∃ L, W.Selection L := by
  obtain ⟨L, hL⟩ := X.d.rowRepresentatives_exists X.compatible W.N hS hK hs hc
    W.localTransport X.coordinate
  refine ⟨L, (W.selection_iff hc hS hK hs L).mpr ⟨W.point, hL.mem, ?_, ?_⟩⟩
  · intro b hb m hm z hz h
    exact hL.unique b hb m hm ⟨z, hz, (X.d.equivalent_iff hc (W.point b) (W.point m) z).mp h⟩
  · intro b hb
    obtain ⟨m, hm, z, hz, h⟩ := hL.covers b hb
    exact ⟨m, hm, z, hz, (X.d.equivalent_iff hc (W.point m) (W.point b) z).mpr h⟩

include hc hS hK hs in
theorem selection_sum
    (hint : ∀ᶠ v in cofinite, localSection X.image v ∈ quotientLevels (q.map X.i) (K X.i) v)
    (he : IsElliptic (G.component X.i).reductive X.s ↔
      IsElliptic (Q.component (q.index X.i)).reductive X.image)
    {L : Finset W.B} (hL : W.Selection L) :
    (∑ b ∈ L, (W.row b).mass K) =
      invariantWeight (Q.component (q.index X.i)).reductive S
        (quotientLevels (q.map X.i) (K X.i)) X.image * X.value := by
  have hp := (W.selection_iff hc hS hK hs L).mp hL
  simp_rw [fun b => (W.descent b).2]
  exact X.d.rawMass_sum W.N X.compatible hc hp W.distinct W.projection hS hK hs
    W.localTransport W.transport hint he

end Rows
end Langlands.Stabilization.Geometric.Descent.InvariantTerm
