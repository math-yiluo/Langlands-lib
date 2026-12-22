import Langlands.Endoscopy.CoTempered.OrderedResidual
import Langlands.Endoscopy.CoTempered.LeviEndpoint
import Langlands.Endoscopy.CoTempered.SwapDeterminant
import Langlands.Endoscopy.CoTempered.SwapRealization

/-! # The ordered orbital inputs to the paired Levi comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet HarmonicAnalysis PacketTable.Transfers
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart LeviCycles
open scoped Classical
universe u t v k i g r o a l f b d z j

namespace OrderedLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

/-- Input on either side of the swap. In the assigned case the permutation
and multiplicity hypothesis both concern the original tempered row. -/
def Row (B : PacketTable.{t,v,k,i,g,max g r,o} K) (x : Key K)
    (ε : A (B.P x).I → (B.group x).X) : Prop :=
  let outer := B.C.kind (B.P x).group = .evenO ∧ x.G ≠ Index.splitEven 0
  (¬ outer → ∀ s, ε s = 1) ∧
  ((x.G.Tempered x.ψ ∧ (B.packet x).MultiplicityFree ∧
    (outer → ∃ (I : IndexTwo (B.group x).identity.toSubgroup) (t : B.S.DetTwist (B.P x).group),
      Nonempty (B.Action x t) ∧ ∀ s, ε s = if s ∈ (B.P x).family.plus then 1 else I.ε)) ∨
   ∃ (J : InfinitesimalData.{t,v,k,z} B.C) (X : B.AubertRow J x) (M : B.Models),
    X.Assigned (B.duality M) ∧ (B.packet X.swap.original).MultiplicityFree ∧
    (outer → Nonempty X.swap.Blocks ∧ ∃ T : SwapDeterminant.Data.{t,v,k,i,g,r,o,j} M X.swap,
      ∀ s, ε s = SwapDeterminant.shift T s))

set_option maxHeartbeats 2000000 in
/-- Product formulas on the actual residual orbital distributions of `Y`.
The residual transfer and component comparison are consequences of geometry. -/
structure Orbital (F : R.LeviFactors p) (U : R.linear.Twists p) (w : p.Weyl)
    {s : A (B.P p.residual).I} (Y : D.OrderedCuts p.residual s) (ε : (B.group p.residual).X) where
  T : LeviCycles.Blocks.{t,v,k,i,g,max g r,o,d,g} U w
  Ξ : Type g
  Λ : Ξ → (((∀ j, T.Γ j) × Y.groupOrbits.Regular) → ℂ) →ₗ[ℂ] ℂ
  left : Ξ → Distribution (R.linear.Levi p)
  right : Ξ → Distribution (T.H.X × LeviCycles.Pair D p.residual s)
  source : ∀ ξ (f : SignedGLTest.Tests R.linear),
    (∀ j y, f (p.gl j) (U.θ (p.gl j) y) = f (p.gl j) y) →
    ∀ h, left ξ (LeviProduct.source (R := R) (p := p) ε (SignedGLTest.tensor p f) h) =
      Λ ξ (fun q => T.O.productSum q.1 (SchwartzBruhat.piTensor (T.cycleTest f)) *
        OrderedResidual.source Y q.2 h)
  target : ∀ ξ y k, right ξ (SchwartzBruhat.tensor (T.targetTest y) k) =
    Λ ξ (fun q => T.E.productSum q.1 (SchwartzBruhat.piTensor y) * OrderedResidual.target Y q.2 k)
  normalization : ∀ φ g (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
    (∀ ξ, left ξ φ = right ξ (SchwartzBruhat.tensor g (sumTest D p.residual s k))) →
    LeviProduct.pairedTrace F w s ε φ = T.stable g * ∑ j, (D.E p.residual s).value (k j)

set_option maxHeartbeats 2200000 in
/-- The GL sources, row and residual cut at each component are fixed
before the choice of descent and Weyl element. -/
structure Presentation (R : D.Operators) (p : B.Presentation x) where
  θ : ∀ b, MulAut (R.linear.points b)
  T : R.linear.Sources p θ
  F : R.LeviFactors p
  involution : ∀ j, Function.Involutive (θ (p.gl j))
  lift : ∀ w m, (R.lift p w).act m =
    (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
      (w.flip j) (m.1 (w.perm.symm j)), m.2)
  ε : A (B.P p.residual).I → (B.group p.residual).X
  row : Row.{t,v,k,i,g,r,o,z,j} B p.residual ε
  Y : ∀ s, D.OrderedCuts p.residual s
  geometry : ∀ s, OrderedResidual.Geometry (Y s)
  orbit : ∀ U, R.linear.Descends p θ T U → ∀ w s,
    Nonempty (Orbital.{t,v,k,i,g,r,o,a,d} F U w (Y s) (ε s))

end OrderedLevi

set_option maxHeartbeats 2500000 in
/-- Ordered orbital formulas give all the paired transfers for the same
operators and field as the unpaired data. -/
def OrderedLeviStatement : Prop :=
  OrderedImageStatement.{t,v,k,i,g,max g r,o,a} → OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    (R : D.Operators) {x : Key K} (p : B.Presentation x), B.TrivialEndpoint → D.ECR2 p.residual →
    (∃ na : NonarchimedeanGroup (B.group x).X,
      letI := na
      ∀ c : p.Class, ∃ (Z : R.GenericRealization p c)
        (H : ArthurOperatorData.{g,max g r,u,f,b,0} (Z.model.rep (R.linear.inducing p c))
          Z.lift Z.scalar Z.family),
        HEq H.lifts.F A.P.F ∧ HEq H.lifts.E (baseExtension A.P.F) ∧ HEq H.lifts.ψ A.ψF) →
    OrderedLevi.Presentation.{t,v,k,i,g,r,o,a,d,z,j} R p →
    ArthurPresentation.{u,t,v,k,i,g,max g r,o,a,l,f,b} A R p ∧
    ∀ s, Generic.ProductECR B (B.packet p.residual) (D.E p.residual s)

end Langlands.Endoscopy.CoTempered
