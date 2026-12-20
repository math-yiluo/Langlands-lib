import Langlands.Endoscopy.CoTempered.JacquetCentral
import Langlands.Endoscopy.CoTempered.JacquetHead
import Langlands.Endoscopy.CoTempered.HNTNegative

/-! # Derivative strings for the actual summands of a packet induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open Langlands.MoeglinWaldspurger MixedPoints MixedOccurrence MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h f q

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {T : JacquetTable B W} (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p) (P : F.TopologicalData)

/-- A negative derivative model on table classes. The embedding input reads
the chosen line of the opposite standard module. The two upper bounds concern
undivided powers, one beyond the GL order and the other beyond the block count. -/
structure JacquetNegative where
  ρ : P.CuspidalDatum.{max f q,f}
  x : ℝ
  z : ℤ
  offset : 2 * (x + (z : ℝ)) + (c.X.D.b : ℝ) = 1
  line : Λ → Prop
  gl : line (S.dual c.mark.ρ)
  N : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  U : Equiv.Perm (TableIrr B)
  action : JacquetHead.Action D.dual U
  H : Negative.{f,q,max (r+1) g v} F P ρ x N (fun _ => True)
  sub : ∀ (π : (B.group c.pres.residual).Irr.{g,r}) (m : HalfMultisegment Λ)
    (G' : LocalGroup.{g}) (τ : G'.Irr.{g,r}), S.IsStandardModule π m τ → S.Embeds π m τ
  read : ∀ (G : B.C.G) (π : B.S.Irr G) (m : HalfMultisegment Λ) (G' : LocalGroup.{g})
    (τ : G'.Irr.{g,r}), m.Positive → G'.Tempered τ →
    S.Embeds (H := B.Y.group G) π m τ →
    H.rel (JacquetHead.project S line c.X.D.b z m) ⟨G,π⟩
  commute : ∀ d, 2 ≤ d → ECR.AubertDerivative U (N d) (T.jac c.X.block d)
  negative : ∀ a b, H.rel a b → ∀ (y : ℤ) (d : ℕ), 2 ≤ d →
    2 * (x + (y : ℝ)) + (d : ℝ) = 1 →
    ∀ k a', Highest.{f,q} F P ρ x a y k a' → (N d ^ (k+1)) (atom b) = 0
  positive : ∀ (σ : TableOcc B) d, 2 ≤ d →
    (T.jac c.X.block d ^ ((TableOcc.param T.L σ).count (c.X.block,d) + 1))
      (atom (TableOcc.code σ)) = 0

namespace JacquetNegative
variable {D F P} (M : JacquetNegative.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} D F P)

/-- The inducing GL head on the distinguished line. -/
def base : Multisegment := JacquetHead.project S M.line c.X.D.b M.z c.mark.hnt.m₀

/-- The two starting points for the negative derivative strings, on the
individual inducing member and each highly non-tempered summand. -/
def Starts (A : JacquetAmbient c T D) : Prop :=
  M.H.rel M.base (M.U.symm (TableOcc.code D.occ)) ∧
    ∀ s, c.highly s → M.H.rel (M.base + doubled M.z (c.X.D.b / 2))
      (M.U.symm (TableOcc.code (A.dual s)))

end JacquetNegative

/-- Specialize the negative derivative comparison and the two chains to
the packet setting. The one-block central presentation is used only for
the odd, empty branch. -/
def JacquetChainsStatement : Prop :=
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  HNTNegativeStatement.{f,q,w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  MixedPointsStatement.{f,q} → HNTRunsStatement.{f,q} →
  HNTChainsStatement.{f,q,w,max o t,o} → JacquetCentralStatement.{u,g,r,i,o,w,t,v,k,a,l} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p} {P : F.TopologicalData}
    (M : JacquetNegative.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} D F P)
    (A : JacquetAmbient c T D) (H : A.Laws),
    ExistenceInputs c.N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b →
    M.Starts A ∧ Nonempty (HNTChains.Data.{f,q,w,max o t,o} F P M.ρ M.x (A.setting H)) ∧
    ((¬Even c.X.D.b → (∀ n, (c.X.block,n) ∉ c.X.φ₀) → Nonempty (JacquetCentral c)) →
      (∀ (π : (B.group c.key).Irr.{g,r}) (m : HalfMultisegment Λ)
        (τ σ : (B.group c.T.τ).Irr.{g,r}),
        S.IsStandardModule π m τ → S.IsStandardModule π m σ → τ = σ) →
      (A.setting H).Inputs)

end Langlands.Endoscopy.CoTempered
