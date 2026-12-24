import Langlands.Stabilization.Geometric.Descent.IndexedProjection
import Langlands.Stabilization.Geometric.Descent.IndexedRows

/-! # Applying the ordinary projection to the levels of a descendant -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {l : H.Index}

/-- Ordinary projection at the admissible elliptic labels of one unipotent block,
using a presentation of the given central torus as a quotient kernel. -/
def RawInvariant.ThroughQuotient (a : RawInvariant ζ S) (C : CoefficientFamilies.{u,v,w,r} D)
    (l : H.Index) (L : ∀ i, Levels (H.component i).G) : Prop :=
  ∃ (P : GlobalKGroup F) (q : GlobalCentralExtension H P) (h : Z = q.globalKernel),
    (by
      subst Z
      exact ∀ e : ↥(D.ΓunipAt (H.indices S l)), e.val ∈ D.Γell → D.admissibleΓ e.val →
        a.Projection C e.val L : Prop)

namespace UnipotentIndices.Ratios

variable {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    (M : Ratios D l hb hS) (a : RawInvariant ζ S)

/-- The raw function evaluated on the pure representatives with the chosen measures. -/
def rawAt (b : ↥(UnipotentIndices H S l)) : ℂ := a (M.lifts.rep b) (M.measure b)

theorem projection_of_quotient [Fintype ↥(UnipotentIndices H S l)]
    {C : CoefficientFamilies.{u,v,w,r} D} {L : ∀ i, Levels (H.component i).G}
    (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u}) (hc : UnipotentClassStatement.{u})
    (hL : ∀ i, HyperspecialOutside S (L i))
    (hm : ∀ b : ↥(UnipotentIndices H S l), ∃ g, ConjugatesOutside S (L l) (rep b) g)
    (hi : C.EllipticInputs) (ha : a.ThroughQuotient C l L) :
    RowProjection M.lifts C (M.rawAt a) (H.indices S l) := by
  obtain ⟨P, q, h, ha⟩ := ha
  subst Z
  exact M.projection a hL hu hm hi (fun b _ => (hc D L hL _ (M.lifts.unip b)).1) ha

end UnipotentIndices.Ratios

namespace InvariantTerm

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {U : GeometricTests χ S} {A : DistributionBasis χ S U} {e : A.Γ}
    {X : InvariantTerm.{u,v,w,r} A e} {K : ∀ i, Levels (G.component i).G}

/-- A level lift together with the levels for the descendant coefficient problem.
Only the level of the chosen component is specified by pullback along the inclusion. -/
structure DescendantLevels (X : InvariantTerm.{u,v,w,r} A e) (K : ∀ i, Levels (G.component i).G) where
  g : AdelicGroupPoints F (G.component X.i).G
  level : g ∈ CentralQuotient.levelLifts (q.map X.i) S (K X.i) X.image
  L : ∀ j, Levels (X.H.component j).G
  atLift : L X.l = X.E.levels (K X.i) g
  hyperspecial : ∀ j, HyperspecialOutside S (L j)
  reps : ∀ V : Finset (Place F), Nonempty (X.H.UnipotentRepresentatives V)

namespace DescendantLevels

variable (Y : X.DescendantLevels K)

theorem hyperspecial_at : HyperspecialOutside S (X.E.levels (K X.i) Y.g) :=
  Y.atLift ▸ Y.hyperspecial X.l

variable (hb : UnipotentBoundedStatement.{u}) (ho : UnipotentOutsideStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (ha : AdelicLevels (K X.i))

include hb ho hS ha in
theorem meets (b : ↥(UnipotentIndices X.H S X.l)) :
    ∃ t, ConjugatesOutside S (Y.L X.l) (UnipotentIndices.rep b) t := by
  rw [Y.atLift]
  exact UnipotentIndices.meets X.D hb ho hS Y.reps Y.hyperspecial_at (X.E.adelicLevels ha Y.g) b

include Y hb ho hS ha in
theorem pair_meets (hc : RationalComponentRatioStatement.{u})
    (hK : HyperspecialOutside S (K X.i)) (hs : BoundedOutside S X.s)
    (b : ↥(UnipotentIndices X.H S X.l)) : (X.pairAt hc b).Meets S (K X.i) := by
  have hg := Y.level
  unfold image at hg
  rw [(q.toCentralExtension.componentQuotient X.i).levelLifts_eq hS hK hs] at hg
  have hm := Y.meets hb ho hS ha b
  rw [Y.atLift] at hm
  exact X.E.pair_meets hc hg.2 (X.pairAt hc b) (UnipotentIndices.rep b) rfl hm

include ho ha in
theorem projection [Fintype ↥(UnipotentIndices X.H S X.l)]
    (M : UnipotentIndices.Ratios X.D X.l hb hS) (a : RawInvariant X.character S)
    (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u}) (hcl : UnipotentClassStatement.{u})
    (hi : X.C.EllipticInputs) (hp : a.ThroughQuotient X.C X.l Y.L) :
    RowProjection M.lifts X.C (M.rawAt a) (X.H.indices S X.l) :=
  M.projection_of_quotient a hu hcl Y.hyperspecial (Y.meets hb ho hS ha) hi hp

end DescendantLevels
end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
