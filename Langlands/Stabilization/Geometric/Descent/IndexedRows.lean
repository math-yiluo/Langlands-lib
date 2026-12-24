import Langlands.Stabilization.Geometric.Descent.IndexedLifts
import Langlands.Stabilization.Geometric.Descent.CompatibleExpansion

/-! # Invariant descent rows from rational unipotent indices -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S}
    {hc : RationalComponentRatioStatement.{u}} {hb : UnipotentBoundedStatement.{u}}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}

namespace InvariantTerm

/-- Measures, coefficients and their compatibilities at the specified representatives
of the rational unipotent classes on a descendant. -/
structure IndexedRows (X : InvariantTerm.{u,v,w,r} A e) (K : ∀ i, Levels (G.component i).G)
    (f : RawInvariant χ S) (hc : RationalComponentRatioStatement.{u})
    (hb : UnipotentBoundedStatement.{u}) (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) where
  g : AdelicGroupPoints F (G.component X.i).G
  level : g ∈ CentralQuotient.levelLifts (q.map X.i) S (K X.i) X.image
  hyperspecial : HyperspecialOutside S (X.E.levels (K X.i) g)
  U : ∀ V : Finset (Place F), Nonempty (X.H.UnipotentRepresentatives V)
  M : UnipotentIndices.Ratios X.D X.l hb hS
  N : NormalizedRows M.lifts (X.H.indices S X.l)
  a : ↥(UnipotentIndices X.H S X.l) → ℂ
  projection : letI := (UnipotentIndices.finite (U S).some X.l).fintype
               RowProjection M.lifts X.C a (X.H.indices S X.l)
  transport : X.d.RowTransport N a
  localTransport : ∀ b, X.d.Transportable (N.lift b)
  row : ↥(UnipotentIndices X.H S X.l) → InvariantRow A
  block : ∀ b, (row b).label.1 = e.1
  raw : ∀ b, (row b).Descends K X.R M.lifts a b (X.pairAt hc b)
  realized : ∀ b, f.Realized (row b)

namespace IndexedRows

variable {X : InvariantTerm.{u,v,w,r} A e} (W : X.IndexedRows K f hc hb hS)
    (ho : UnipotentOutsideStatement.{u}) (ha : AdelicLevels (K X.i))

/-- Use exactly the classes represented by rational unipotent points at this lift. -/
def rows : X.Rows K where
  B := ↥(UnipotentIndices X.H S X.l)
  finite := (UnipotentIndices.finite (W.U S).some X.l).fintype
  P := W.M.lifts
  N := W.N
  distinct := W.M.distinct W.N
  a := W.a
  projection := W.projection
  transport := W.transport
  localTransport := W.localTransport
  g := W.g
  level := W.level
  u := UnipotentIndices.rep
  normalized := W.M.normalized
  meets := UnipotentIndices.meets X.D hb ho hS W.U W.hyperspecial (X.E.adelicLevels ha W.g)
  pair := X.pairAt hc
  product _ := rfl
  row := W.row
  block := W.block
  raw := W.raw

theorem complete : (W.rows ho ha).Complete := fun p _ => (X.existsUnique_pairAt hc p).exists

end IndexedRows
end InvariantTerm

/-- Assemble the rows over all classes with nonvanishing weight, using a single
ambient raw coefficient function. -/
def InvariantSum.ofIndices (Z : InvariantSum.{u,v,w,r} A e K)
    (ho : UnipotentOutsideStatement.{u}) (ha : ∀ i, AdelicLevels (K i))
    (W : ∀ c (h : Z.weight c ≠ 0), (Z.term c h).IndexedRows K f hc hb hS) : Z.CompleteRows f where
  rows c h := (W c h).rows ho (ha _)
  complete c h := (W c h).complete ho (ha _)
  raw c h := (W c h).realized

end Langlands.Stabilization.Geometric.Descent
