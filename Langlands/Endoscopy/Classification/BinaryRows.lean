import Langlands.Endoscopy.Classification.BinaryCounts
import Langlands.Endoscopy.Classification.OrthogonalTests
import Langlands.Endoscopy.Tempered.ComponentEarlyRows

/-! # Binary comparisons as inputs to the tempered step -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Aubert.Twisted
open Tempered Tempered.InducedLabels
universe u v w i h o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop)
    (G : Index (Quadratic (localWeilGroup F)))

/-- An alternative to the isolated count bound for a nonsplit binary torus.
Only normalized indicators at the identity occur here. -/
def BinaryIdentity (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  let H := B.group x
  let T := (L.transfer G.extension).L x
  ∀ J : OpenSubgroup H.X, ∃ (K : OpenSubgroup H.X) (hk : IsCompact (K : Set H.X))
    (hle : K ≤ H.identity), K ≤ J ∧ ∃ f, T.matching T.principal f (H.torusTest K hk hle 1) ∧
      ((B.C.kind (B.P x).group).index : ℂ) * T.extendedTheta f = 2

/-- Data before deriving any positivity of the binary packet. -/
def BinaryIsolation (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  let H := B.group x
  ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ Z.Comparisons (L.transfer G.extension) ∧
    Nonempty (Presentations (L.ops G.extension) (PacketTable.Presentation.whole B x)) ∧
    (∀ q : G = binaryIndex F, B.EvenAction x ∧ ∃ (D : IndexTwo H.identity.toSubgroup)
      (e : ReciprocityCandidate F), (∀ t, D.conjugation t = t⁻¹) ∧ L.BinaryRay F e (q ▸ ψ)) ∧
    (G ≠ binaryIndex F → (∀ π, E.total π ≤ 1) ∨ B.EvenAction x ∧ L.BinaryIdentity F G ψ)

/-- Use the ordinary component rows away from the two binary cases. -/
structure PadicRows (N : ℕ) : Prop where
  restricted : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree = N →
    (L.componentClaims C).Below H → C.restricted H
  rows : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree = N →
    (L.componentClaims C).Below H → C.restricted H → ∀ φ, H.Tempered φ →
      ((L.table H.extension).group (H.key φ)).OrthogonalIdentity F H ∧
        (H.Binary → L.BinaryIsolation F H φ) ∧ (¬ H.Binary → ComponentRows L C row H φ)

end LocalSystem

/-- Supply the isolated binary rows, then the early stages and positive
forms for the tempered range at the chosen degree. -/
def BinaryRowsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} W) (C : Comparisons W)
      (row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop),
      (∀ G : Index (Quadratic W), G.Binary → ∀ ψ, G.Tempered ψ →
        ((L.table G.extension).group (G.key ψ)).OrthogonalIdentity F G →
        L.BinaryIsolation F G ψ → ComponentRows L C row G ψ ∧ L.TemperedTests G ψ ∧
          (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
      (∀ N, L.PadicRows F C row N → ∀ G : Index (Quadratic W), G.degree = N →
        ComponentEarlyRows L C row G ∧ (RowPrinciples row → L.ComponentEarly C G ∧
          ((L.componentClaims C).Below G → ∀ ψ, G.Tempered ψ → L.TemperedTests G ψ ∧
            (L.table G.extension).UnitaryMembers (G.key ψ))))

end Langlands.Endoscopy.Classification
