import Langlands.Endoscopy.Tempered.CriticalStepStatement

/-! # The component selected by a connected packet row -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q

namespace CriticalRow
variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)

/-- Read off the simple parent of every good occurrence. -/
def Tags (C : E.L.signs.Classes (P.B.P P.x).family) : Prop :=
  ∀ j, E.row.block (C.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j

/-- An origin in the summation range, given by the actual occurrence
vector of the word before taking the central quotient. -/
def Marked (y : Signs.X E.A E.regime) : Prop :=
  ∃ (C : E.L.signs.Classes (P.B.P P.x).family) (t : E.L.signs.raw),
    E.Tags C ∧ (∀ z, (P.B.P P.x).family.collapse (P.p.component P.z) z = t.val (C.tag z)) ∧
    E.A.project t = y.val

/-- Both packet tests cut out exactly this fiber, for every admissible
reading of the simple classes. -/
def Selects (y : Signs.X E.A E.regime) : Prop :=
  E.Marked y ∧ (∀ z, E.Marked z → z = y) ∧
  ∀ C, E.Tags C → ∀ z : Signs.X E.A E.regime,
    let loc := E.D.distinguished.loc
    (Signs.AtPacket E.localSigns C (E.coords.read (loc.fromN (loc.normalizer (E.lifts.u z))))
      (P.p.component P.z) ↔ z = y) ∧
    (Signs.AtPacket E.localSigns C (E.coords.read (loc.fromS (loc.semisimple (E.lifts.s z))))
      (P.p.component P.z) ↔ z = y)

end CriticalRow

/-- Specialize the restricted implication and identify its single
distinguished packet fiber inside the full comparison range. -/
def CriticalOriginStatement : Prop :=
  WeakGlobalizationStatement.{I,K,B,u,O,x,S,U,S,0,0} →
  StandardRowStatement.{u,v,w,i,g,r,o,a,I,x} →
  PacketSignsStatement.{I,U,i} →
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P),
    P.B.Presents P.x →
    E.Restricted.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q} →
    P.CriticalDegree E.setting E.simple ∧
    (∃ y, E.Selects y) ∧
    (E.Principal.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q} ∨
      E.Companion.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q})

end Langlands.Endoscopy.Tempered
