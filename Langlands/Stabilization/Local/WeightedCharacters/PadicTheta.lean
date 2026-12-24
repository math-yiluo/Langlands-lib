import Langlands.Stabilization.Local.WeightedCharacters.TraceTransfer
import Langlands.Stabilization.Local.ConditionalComparison
import Langlands.Stabilization.Local.EndoscopicAssembly

/-! # The p-adic compact theta comparison on the rows of a weighted character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Classical MeasureTheory
open Spectral Chamber Schwartz GMFamily

universe u v w k r i b e z j d

variable {W : Type k} [Group W] [TopologicalSpace W]
    {H : LocalComparison.{u,v,w,k,r,i} W} (G : H.Geometry) (l : H.Λ)

/-- Identify the endpoints of the geometric links of VIII.4.3 with the
compact and almost compact coordinates of the spectral comparison. -/
structure PadicInterval where
  L : Type w
  [order : PartialOrder L]
  [bot : OrderBot L]
  [top : OrderTop L]
  [finite : Fintype L]
  M : L → LeviChart.{u,b,v}
  D : LinkPair M ↥(G.regular l ⊤)
  ambient : (M ⊤).orb.compact.Q ≃ₗ[ℂ] (H.A ⊤).Q
  levi : (M ⊥).orb.almost.Q ≃ₗ[ℂ] (H.B l).Q
  idx : (M ⊥).Index ≃ (H.B l).Index
  orbital : ∀ a x, (H.B l).eval (idx a) (levi x) = (M ⊥).orb.almost.eval a x
  ordinary : ∀ a f, D.I ⊤ a ((M ⊤).orb.ofCompact f) = G.ordinary l ⊤ a.val (ambient f)
  endoscopic : ∀ a f, D.IE ⊤ a ((M ⊤).orb.ofCompact f) = G.endoscopic l ⊤ a.val (ambient f)
  theta : ∀ f, levi (D.θ ⊥ f) = H.θ l ⊤ (ambient f)

attribute [instance] PadicInterval.order PadicInterval.bot PadicInterval.top PadicInterval.finite

namespace PadicInterval

variable {G l} (A : PadicInterval.{u,v,w,k,r,i,b} G l)

/-- Support, descent and elliptic separation inputs to VIII.4.3. -/
structure ComparisonData where
  U : Type u
  [group : Group U]
  [action : MulAction U (A.M ⊥).G]
  supp : ↥(G.regular l ⊤) → Set (A.M ⊥).G
  support : A.D.Support U supp
  E : Type e
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  R : Finset E
  symmetry : ∀ x ∈ R, -x ∈ R
  a : Submodule ℝ E
  Λ : AddSubgroup a
  full : FullLattice Λ
  σ : Measure (RealTorus Λ)
  [haar : σ.IsAddHaarMeasure]
  [prob : IsProbabilityMeasure σ]
  ω : parabolics R a → a → ℝ
  partition : IsPartition ω
  J : Type j
  descent : A.D.Descent.{u,b,v,w,v,e,j,d} J E
  Rep : Type z
  tr : Rep → (A.M ⊥).orb.compact.Q →ₗ[ℂ] (Torus Λ → ℂ)
  elliptic : A.D.Elliptic σ ω descent tr

attribute [instance] ComparisonData.group ComparisonData.action ComparisonData.norm
  ComparisonData.inner ComparisonData.dim ComparisonData.haar ComparisonData.prob

/-- The stable compact theta sums in the height slices of VIII.3.4.
The coefficients are compared before evaluation on a test. -/
structure Assembly where
  Δ : Diagram.{u,v,w}
  P : TransferChart.{u,b,v,w,w} (A.M ⊥) Δ
  Φ : (A.M ⊤).orb.compact.Q →ₗ[ℂ] ((A.M ⊥).A → Δ.Extended)
  realizes : P.Realizes Φ (A.D.θE ⊥)
  param : ↥(H.P.lower l) → Δ.E
  row : ∀ t, (H.C.levi l t).rows.regular → (P.rows (param t)).regular
  determines : ∀ t, (H.C.levi l t).rows.Determines
  coeff : ∀ t a, (H.C.levi l t).rows.coeff a =
    ((P.rows (param t)).coeff (row t a)).embDomain A.idx.toEmbedding
  first : ∀ t a,
    let g := H.C.mid l t
    let p := param t
    let j := (row t a).val
    (H.R.SB g).eval a.val (H.R.ordinary.proj g (H.C.thetaE H.f l t)) =
      (Δ.stable (Δ.top p)).eval j (Φ (A.ambient.symm H.f) (P.ht p j) (Δ.top p))

end PadicInterval

/-- The geometric input to MW X.4.5(i), p. 1196, over a p-adic field.
The first assertion computes the transfer row on every height slice. -/
def PadicThetaStatement : Prop :=
  (∀ {M : LeviChart.{u,b,v}} {Δ : Diagram.{u,v,w}} (P : TransferChart.{u,b,v,w,w} M Δ)
    (x : M.orb.almost.Q) (y : M.A) (p : Δ.E) (a : (P.rows p).regular),
    (Δ.stable (Δ.top p)).eval a.val (P.transfer x y p) = HeightChart.point y (P.ht p a.val) *
      Finsupp.linearCombination ℂ M.orb.almost.eval ((P.rows p).coeff a) x) ∧
  (LinkPair.ComparisonStatement.{u,b,v,w,v,u,e,z,j,d} → OrbitalChart.CompactClassStatement.{u,b,v} →
    CuspidalSeparationStatement.{e,u,z} →
    ∀ {W : Type k} [Group W] [TopologicalSpace W]
      {H : LocalComparison.{u,v,w,k,r,i} W} (G : H.Geometry)
      (A : ∀ l, PadicInterval.{u,v,w,k,r,i,b} G l),
      (∀ l, Nonempty (PadicInterval.ComparisonData.{u,v,w,k,r,i,b,e,z,j,d} (A l))) →
      (∀ l, Nonempty (A l).Assembly) → G.ThetaComparison)

end Langlands.Stabilization.Local.WeightedCharacters
