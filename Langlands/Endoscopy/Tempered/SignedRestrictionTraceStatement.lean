import Langlands.Endoscopy.Tempered.ResidualWhittakerCountStatement
import Langlands.Endoscopy.Tempered.CommonCellStatement
import Langlands.Endoscopy.Tempered.WhittakerRestrictionTraceStatement

/-! # The shifted ordinary chart and the connected value of a signed word -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification PacketTable GenericIntertwining Whittaker
open WhittakerRestriction InducedWhittaker MeasureTheory HarmonicAnalysis
open scoped Classical

universe u v w i g r o a j t q f k l d

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

/-- Representative used for the ordinary equation, in the ambient group of points. -/
def corrected : (P.B.group P.x).X :=
  ((P.R.model P.p).lift (1,S.ε) : (P.B.group P.x).X) * (P.R.lift P.p P.z.toWeyl).rep

/-- The residual shift can also be put on the right. Test its component by
an ambient determinant character whose restriction reads the residual factor. -/
def Correction : Prop :=
  let x := (P.R.lift P.p P.z.toWeyl).rep
  let m := (P.R.model P.p).lift (1,S.ε)
  S.corrected = x * (m : (P.B.group P.x).X) ∧
  (∀ [NonarchimedeanGroup (P.B.group P.x).X] (c : P.p.Class) (Z : P.R.GenericRealization P.p c)
      (u : Lift Z.model.D Z.model.D),
      u.rep = (Z.model.levi (1,S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ↔
        u.rep = S.corrected) ∧
  ∀ δ : (P.B.group P.x).X →* ℂˣ,
    (∀ z, (δ z : ℂ) = if z ∈ P.H then 1 else -1) →
    (∀ t : P.parabolic, (δ t.val : ℂ) =
      if ((P.R.model P.p).project t).2 ∈ (P.B.group P.p.residual).identity then 1 else -1) →
    (S.corrected ∈ P.H ↔ (x ∈ P.H ↔ P.z.s₀ ∈ (P.B.P P.p.residual).family.plus))

end TablePlace.SignedSource

set_option maxHeartbeats 2600000 in
/-- For an even orthogonal residual group of positive degree, use the shifted
ordinary equation on the full induction before restriction to connected tests. -/
def SignedRestrictionTraceStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}),
    0 < P.p.residual.G.degree → P.B.C.kind (P.B.P P.p.residual).group = .evenO →
    S.Correction ∧
    ∀ (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (hu : U ≤ P.H),
    S.ConnectedLines → S.CommonCell U χ →
    let c := (P.B.packet P.p.residual).toSupport
    let R := fun b => P.R.ind P.p (c b)
    let T := fun b => P.R.selfMap P.p P.z (c b)
    let N := U.subgroupOf P.H
    let ξ := χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom
    P.H.index = 2 ∧ (∑ b, Module.finrank ℂ (functionals U χ (R b))) = 2 ∧
    (∀ b (ℓ : functionals U χ (R b)) y, ℓ.val (T b y) = ℓ.val y) ∧
    ∃ hS : ∀ b, IsAdmissible ((R b).comp P.H.subtype),
      ∀ Δ : ∀ b, Splitting.{g,max g r,l,d} ((R b).comp P.H.subtype),
      (∀ b a, Outer.AtMostOne N ξ ((Δ b).rep a)) →
      ConnectedTrace P.H (P.B.group P.x).identity.isOpen (P.B.group P.x).haar P.haar R
        (fun b => P.R.adm P.p (c b)) hS T Δ N ξ ∧
      ∃ f, (∀ a, theta P.haar Δ a f = if Generic Δ N ξ a then 1 else 0) ∧
        P.R.value P.p P.z (P.extend f) = 1

end Langlands.Endoscopy.Tempered
