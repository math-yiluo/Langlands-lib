import Langlands.Endoscopy.CoTempered.OrderedImages
import Langlands.Endoscopy.CoTempered.OrdinaryInduction
import Langlands.Endoscopy.CoTempered.RationalAubertLeviModels
import Langlands.Endoscopy.CoTempered.RationalTerminalModel
import Langlands.Endoscopy.CoTempered.SwapRealization

/-! # Matched inductions on a connected rational group -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
universe u v w i g r o a l

namespace OrderedConnected
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

abbrev FinRep (G : Type g) [Group G] [TopologicalSpace G] :=
  (SmoothRep.finiteLengthProperty.{g,max (g+1) r} G).FullSubcategory

section
variable {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} {W V : FinRep.{g,r} G}

/-- The matched inducing pair on the Levi and the two identifications of
the actual inductions. -/
structure Models (E : RationalRealization F G) (W V : FinRep.{g,r} G) where
  P : E.OppositeParabolicData
  L : Type g
  [group : Group L]
  [topology : TopologicalSpace L]
  e : P.M ≃ₜ* L
  Y : FinRep.{g,r} L
  τ : FinRep.{g,r} L
  hy : (P.realizeLevi e).IsAubertDual Y.obj τ.obj
  b : W ≅ (P.realizedInductionAction e).obj Y
  μ : V ≅ (P.realizedOppositeInductionAction e).obj τ

attribute [instance] Models.group Models.topology

namespace Models
variable (C : Models E W V)
    (h : RationalAubertOppositeInductionStatement.{g,r})

def total : E.aubertAction.{g,r}.obj W ≅ V :=
  inducedDualModelIso (C.P.realizedOppositeInductionIso C.e h) C.b
    ((C.P.realizeLevi C.e).aubertActionIso C.hy) ≪≫ C.μ.symm

/-- Additional data on the Weyl translate in the reflection case. -/
structure Extensions where
  X : FinRep.{g,r} C.L
  τw : FinRep.{g,r} C.L
  hx : (C.P.realizeLevi C.e).IsAubertDual X.obj τw.obj
  Yt : FinRep.{g,r} G
  a : Yt ≅ (C.P.realizedInductionAction C.e).obj X
  f : X ≅ C.Y
  f' : τw ≅ C.τ
  irreducible : C.τ.obj.IsIrreducible
  countable : Module.rank ℂ C.τ.obj ≤ Cardinal.aleph0

def coefficients (S : C.Extensions) :
    OrdinaryInduction.Coefficients E.aubertAction.{g,r}
      (C.P.realizedOppositeInductionAction C.e) W where
  I := C.P.realizedInductionAction C.e
  DL := (C.P.realizeLevi C.e).aubertAction
  comparison := C.P.realizedOppositeInductionIso C.e h
  X := S.X
  Y := C.Y
  τw := S.τw
  τ := C.τ
  Yt := S.Yt
  a := S.a
  b := C.b
  u := (C.P.realizeLevi C.e).aubertActionIso S.hx
  v := (C.P.realizeLevi C.e).aubertActionIso C.hy
  f := S.f
  f' := S.f'
  irreducible := S.irreducible
  countable := S.countable

/-- The two unextended maps deform, using the given target model `μ`. -/
def Regular (R : W ⟶ W) (A : V ⟶ V) : Prop :=
  R ≠ 0 ∧ A ≠ 0 ∧ ∃ S : C.Extensions,
    let P := C.coefficients h S
    Nonempty (Deformation (dualMap E.aubertAction (C.total h) P.middle (R ≫ P.extension.inv)).hom
      (A ≫ C.μ.hom ≫ (C.P.realizedOppositeInductionAction C.e).map S.f'.inv).hom)

end Models
end

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)

/-- Rational Levi comparisons for the actual spaces. Only the single-block
case uses the two Levi extensions. -/
def Comparisons (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
    (ho : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  let e := OrderedImages.along (B := B)
    (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∀ d : (B.packet q.residual).Occ,
    let j := (B.packet q.residual).toSupport d
    let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
    ∃ (s : IsSmooth (R.ind q j)) (m : (SmoothRep.of _ s).HasFiniteLength)
      (t : IsSmooth (R.ind p c)) (n : (SmoothRep.of _ t).HasFiniteLength),
      let W' : FinRep.{g,r} (B.group x).X := ⟨SmoothRep.pullback e (SmoothRep.of _ s),
        SmoothRep.pullbackFunctor_preservesFiniteLength e _ m⟩
      let V : FinRep.{g,r} (B.group x).X := ⟨SmoothRep.of _ t, n⟩
      ∃ C : Models E W' V, p.t = 1 → C.Regular ho
        (ObjectProperty.homMk (SmoothRep.ofHom (pullOperator e (R.selfMap q q.flipAll j))))
        (ObjectProperty.homMk (SmoothRep.ofHom (R.selfMap p p.flipAll c)))

end OrderedConnected

set_option maxHeartbeats 3200000 in
/-- Connected specialization of the matched-induction condition using the
rational Aubert action on finite-length representations. -/
def OrderedConnectedStatement : Prop :=
  OrdinaryInductionStatement.{g,max (g+1) r,g} →
  RationalAubertFunctorInvolutivityStatement.{g,r} →
  ∀ (ho : RationalAubertOppositeInductionStatement.{g,r})
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] (E : RationalRealization F (B.group x).X)
    (hc : ∀ z, z ∈ (B.group x).identity),
    (E.packetModels.{g,r} hc).dual = J.dual (B.P x).group →
    (∀ b, (B.packet p.residual).label (e₀ b) = (Y.packet J).label b) →
    (p.t = 1 → PacketCoordinates.Normalized R q) →
    OrderedConnected.Comparisons X p Y q R h e₀ E ho →
    MatchedInductions.{u,v,w,i,g,max (g+1) r,o,a,l,g} X J p Y q R h

end Langlands.Endoscopy.CoTempered
