import Langlands.Endoscopy.CoTempered.AubertEquivariance
import Langlands.Endoscopy.CoTempered.ChartCatalog
import Langlands.Endoscopy.CoTempered.ChartFactorization
import Langlands.Endoscopy.CoTempered.FieldExchange
import Langlands.Endoscopy.CoTempered.FullAction
import Langlands.Endoscopy.CoTempered.ScalarAssembly
import Langlands.Endoscopy.CoTempered.SignedNormalization
import Langlands.Endoscopy.CoTempered.SwapPresentation
import Langlands.Endoscopy.CoTempered.TerminalAction

/-! # The two inductions in the co-tempered scalar reduction -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates UntwistedGL
universe u t v k i g r o a s z b v₁ v₂

/-- Sufficient comparison data for descending endomorphisms. The last
alternative uses a functor on the full group at a fixed terminal degree. -/
def AubertModel.Descent {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,z} ρ A σ T) : Prop :=
  M.Q.IsStableUnderRetracts ∧
    ((Function.Surjective M.restrict ∨
       (M.restrict.range.index = 2 ∧ ∃ y ∉ M.restrict.range, M.EquivariantAt y)) ∨
      ∃ (hs : IsSmooth σ) (F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,r} ℂ G),
        TerminalAction.Outside M hs F)

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : D.Operators)

set_option maxHeartbeats 2000000 in
/-- Comparisons for one pair of inductions, before choosing either splitting.
Only a single-block presentation needs data on the reflection operator. -/
structure SwapComparison (h : q.residual = Y.swap.original) : Prop where
  induction : ∀ e₀, AssignedBy Y J e₀ →
    (∃ A, FullAction.Induces X J p Y q R h A e₀) ∨ TerminalAction.Induces X J p Y q R h e₀
  signed : p.t = 1 → SignedData R q
  pieces : p.t = 1 → ∀ e₀, AssignedBy Y J e₀ → ∀ d : (B.packet q.residual).Occ,
    let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
    let j := (B.packet q.residual).toSupport d
    ∃ (e : (B.group x).X ≃ₜ* (B.group X.swap.original).X)
      (M : AubertModel.{g,max g r,z} (R.ind p c) (R.selfMap p p.flipAll c)
        ((R.ind q j).comp e.toMonoidHom) (pullOperator e (R.selfMap q q.flipAll j))),
      M.Descent ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise)

end

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    {P : StarPlace.{u,t} V}
    (M : StarFieldModels P (L.table G.extension))

set_option maxHeartbeats 2000000 in
/-- Comparisons in common field coordinates, for all pairs of parabolics
related by the block exchange. -/
structure SwapAnalysis : Prop where
  lift : G.extension = none ↔ P.lift = none
  ground : ∀ H h w, (M.models.weil H h w).val = P.base (CoTempered.ground H w)
  dual : ∀ b w d a, Matrix.trace ((M.rep ((L.table G.extension).C.dualConj b)).val ((w,d),a)).val =
    Matrix.trace ((M.rep b).val (((blockAction P.lift w)⁻¹,d⁻¹),a⁻¹)).val
  closed : ∀ b, ∃ c, M.Swapped b c
  component : ∀ σ : Equiv.Perm (L.table G.extension).C.Block, (∀ b, M.Swapped b (σ b)) →
    ∀ x hx co, SwapComponent σ (U.source x hx co).swap
  signed : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    SignedData (L.ops G.extension) p
  compare : ∀ σ : Equiv.Perm (L.table G.extension).C.Block, (∀ b, M.Swapped b (σ b)) →
    ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (co : p.residual.G.CoTempered p.residual.ψ),
      let X := U.source x hx.bound hx.2
      let Y := U.source p.residual ((residualBound p).trans hx.bound) co
      ∀ (q : (L.table G.extension).Presentation X.swap.original) (ht : q.t = p.t)
        (h : q.residual = Y.swap.original),
        (∀ j, q.gl j = σ (p.gl (Fin.cast ht j))) →
        SwapComparison.{t,v,k,i,g,r,o,a,s,z} X U.J p Y q (L.ops G.extension) h

/-- Statements used to construct the geometric part of the scalar reduction. -/
structure SwapAssemblyLemmas : Prop where
  catalog : ChartCatalogStatement.{u,t,v,k,i,g,max g r,o}
  factor : ChartFactorizationStatement.{t,v,k,i,g,max g r,o,a,b,v₁,v₂,u}
  exchange : FieldExchangeStatement.{u,t,v,k,i,g,max g r,o}
  presentation : SwapPresentationStatement.{u,t,v,k,i,g,max g r,o,s}
  normalization : SignedNormalizationStatement.{t,v,k,i,g,max g r,o,a,s}
  full : FullActionStatement.{t,v,k,i,g,r,o,a,s}
  terminal : TerminalActionStatement.{t,v,k,i,g,r,o,a,s,z}
  equivariance : AubertEquivarianceStatement.{g,max g r,z}

set_option maxHeartbeats 2400000 in
/-- Factorization, normalization and the common swapped presentation used
in `ScalarModels` and `StarLocalModels`, on the given local system. -/
def SwapAssemblyStatement : Prop :=
  SwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z,b,v₁,v₂} →
  EqualExponentStatement.{t,b} → CoTemperedRowsStatement.{t,b} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G → L.TemperedInput G →
    (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ (A : PacketCoordinates (L.table G.extension))
      {P : StarPlace.{u,t} V} (M : StarFieldModels P (L.table G.extension)),
      StandardRange (L.table G.extension) → SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z} L G U M →
      ∀ (Y : A.Charts (L.ops G.extension) G),
      ChartAnalysis.{t,v,k,i,g,max g r,o,a,b,v₁,v₂} Y →
      Factors Y ∧
      (∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
        Normalized (L.ops G.extension) p ∧ ResidualScalars (L.ops G.extension) p) ∧
      ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x),
        ∃ Z : SwapGeometry (L.ops G.extension) U hx.bound hx.2 p,
          p.t = 1 → SwapGeometry.Reflection.{t,v,k,i,g,max g r,o,a,s,z} Z

end Langlands.Endoscopy.CoTempered
