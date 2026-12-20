import Langlands.Endoscopy.Generic.TableCoordinates
import Langlands.Endoscopy.Generic.GermSymmetry

/-! # Local germs and branching for the comparison at a classical split -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Tempered Packet ECR
open ClassicalPacket
universe u v w i g r o j b h z e a m p k l n q

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
  {X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P}
  {w' : WhittakerDatum F X.G} {s : A P.I}

/-- Coordinates specified before the character restriction formula, at a
parameter in the image of the table. -/
structure TableChart (B : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B.C}
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P)
    (w' : WhittakerDatum F X.G) where
  key : ∃ x, B.P x = P
  right : X.μ.IsMulRightInvariant
  onto : Function.Surjective (X.full w').pairing
  β : X.G ≃ₜ* (B.Y.group P.group).identity.toSubgroup
  measure : X.μ.map β = (B.Y.group P.group).haar.comap
    ((↑) : (B.Y.group P.group).identity.toSubgroup → (B.Y.group P.group).X)
  c : X.G ≃ₜ* X.G
  involutive : Function.Involutive c
  fibre : ∀ a, FibreRestriction (B.Y.group P.group) (B.C.kind P.group)
    (fun d : {d : (X.full w').Occ // (X.labels w').ρ d = a} => (X.full w').label d.val)
    ((X.Q.π a).comp β.symm.toMonoidHom) (X.μ.map β) ((β.symm.trans c).trans β)

/-- Only the underlying maps of the coordinates enter the transfer hypothesis. -/
def TableChart.Realizes (H : TableChart B X w') (U : Coordinates X w') : Prop :=
  U.β = H.β.toEquiv ∧ U.c = H.c ∧ ∀ f, (U.lift f).val.val =
    SchwartzBruhat.extendZero (B.Y.group P.group).identity.isOpen
      (Hecke.TestFunction.pullback H.β.symm.toHomeomorph f)

/-- Character germs for the split with the three local symmetry assumptions. -/
structure SplitGerms {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} {s : A P.I}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G)
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀) where
  ψ : UnitaryAdditiveCharacter F
  O : Type m
  [finiteO : Fintype O]
  R : Type p
  [finite : Fintype R]
  plus : R → WhittakerDatum F D.pos.G
  minus : R → WhittakerDatum F D.neg.G
  germs : GermComparison.{h,h,j,j,z,z,m,p,k,l,n,q} ψ X.μ (D.pos.μ.prod D.neg.μ)
    X.Q.characters (D.tensor.characters D.pos D.neg) (averagedMatching D U V N)
    w'.U w'.χ O (fun r => (plus r).U.prod (minus r).U)
    (fun r => prodCharacter (plus r).χ (minus r).χ)
  source : germs.A.Symmetry U.c
  positive : germs.B.Symmetry (productAut V.c (.refl _))
  negative : germs.B.Symmetry (productAut (.refl _) N.c)

/-- The table charts fix the tests and automorphisms for the comparison. -/
def TableGerms (B : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B.C}
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P)
    (w' : WhittakerDatum F X.G) {s : A P.I}
    (D : Factors.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a} F B.S (P := P) s) : Prop :=
  ∃ (H : TableChart B X w') (J : TableChart B D.pos D.pos.w₀) (L : TableChart B D.neg D.neg.w₀),
    ∀ U V N, H.Realizes U → J.Realizes V → L.Realizes N →
      Nonempty (SplitGerms.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l,n,q} X w' D U V N)

/-- Realization of the connected comparison on the given packet table. -/
def TableComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B.C}
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P)
    (w' : WhittakerDatum F X.G) {s : A P.I}
    (D : Factors.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a} F B.S (P := P) s),
    TableGerms.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q} B X w' D →
    Nonempty (Comparison.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l} X w' D)

end Langlands.Endoscopy.Generic
