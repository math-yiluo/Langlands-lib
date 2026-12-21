import Langlands.Endoscopy.Classification.SignedActionApplication
import Langlands.Endoscopy.Classification.SwapEndoscopy
import Langlands.Endoscopy.CoTempered.ArthurPacketOperators
import Langlands.Endoscopy.CoTempered.StarPresentationField
import Langlands.Endoscopy.CoTempered.SwapAssembly

/-! # Ordered transfer and operator comparisons over the common field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
universe u t v k i g r o a s z l f b

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S)
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

set_option maxHeartbeats 1800000 in
/-- The unpaired operators over the ground field, and the product transfers
for the twists descending from the Whittaker-normalized standard modules. -/
def ArthurPresentation : Prop :=
  (∃ na : NonarchimedeanGroup (B.group x).X,
    letI := na
    ∀ c : p.Class, ∃ (Z : R.GenericRealization p c)
      (H : ArthurOperatorData.{g,r,u,f,b,0} (Z.model.rep (R.linear.inducing p c))
        Z.lift Z.scalar Z.family),
      HEq H.lifts.F A.P.F ∧ HEq H.lifts.E (baseExtension A.P.F) ∧ HEq H.lifts.ψ A.ψF) ∧
  ∃ (θ : ∀ b, MulAut (R.linear.points b)) (T : R.linear.Sources p θ)
    (F : R.LeviFactors p),
    (∀ j, Function.Involutive (θ (p.gl j))) ∧
    (∀ w m, (R.lift p w).act m =
      (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
        (w.flip j) (m.1 (w.perm.symm j)), m.2)) ∧
    ∀ U, R.linear.Descends p θ T U → ∀ w s, F.ProductIdentity U w s

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : D.Operators)

set_option maxHeartbeats 2000000 in
/-- Compare the two inductions for just one matching of the residual
labels. No matching of their component characters is required here. -/
def MatchedInductions (h : q.residual = Y.swap.original) : Prop :=
  ∃ e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ,
    (∀ j, (B.packet p.residual).label (e₀ j) = (Y.packet J).label j) ∧
    ((∃ C, FullAction.Induces X J p Y q R h C e₀) ∨ TerminalAction.Induces X J p Y q R h e₀) ∧
    (p.t = 1 → ∀ d : (B.packet q.residual).Occ,
      let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
      let j := (B.packet q.residual).toSupport d
      ∃ (e : (B.group x).X ≃ₜ* (B.group X.swap.original).X)
        (M : AubertModel.{g,max g r,z} (R.ind p c) (R.selfMap p p.flipAll c)
          ((R.ind q j).comp e.toMonoidHom) (pullOperator e (R.selfMap q q.flipAll j))),
        M.Descent ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise))

end

set_option maxHeartbeats 2600000 in
/-- Fieldwise input to the swap, expressed without a choice of permutation
of the full catalog. Only paired one-block presentations require an
operator realization on the tempered side. -/
structure SwapRealization {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (M : (L.table G.extension).Models) : Prop where
  duality : U.J = (L.table G.extension).duality M
  rows : ∀ x h co, PacketTable.AubertFamily.OrderedData (L.transfer G.extension) A.M M
    (U.source x h co).swap
  operators : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    ArthurPresentation.{u,t,v,k,i,g,max g r,o,a,l,f,b} A (L.ops G.extension) p
  pairs : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
    let X := U.source x hx.bound hx.2
    let Y := U.source p.residual ((residualBound p).trans hx.bound) co
    ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
      (h : q.residual = Y.swap.original),
      (∀ j, A.M.Swapped (p.gl (Fin.cast ht j)) (q.gl j)) →
      MatchedInductions.{t,v,k,i,g,r,o,a,s,z} X U.J p Y q (L.ops G.extension) h ∧
      (p.t = 1 → ArthurPresentation.{u,t,v,k,i,g,max g r,o,a,l,f,b} A (L.ops G.extension) q)

set_option maxHeartbeats 2000000 in
/-- The ordered endoscopic rows used to compute ECR2 also identify the
permutation and the component maps in the scalar comparison. -/
def SwapRealizationStatement : Prop :=
  OrderedAubertStatement.{t,v,k,i,g,max g r,o,a,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.TemperedInput G →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → U.Star → U.Virtual → ∀ (_C : PacketCoordinates (L.table G.extension))
      {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (M : (L.table G.extension).Models),
      SwapRealization.{u,t,v,k,i,g,r,o,a,s,z,l,f,b} L G U A M →
      (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) ∧
      SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z} L G U A.M

end Langlands.Endoscopy.CoTempered
