import Langlands.Endoscopy.CoTempered.MaximalReduction
import Langlands.Endoscopy.CoTempered.LocalHalving

/-! # Identifying the maximal reduction with local packet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a k n m

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N)
    {E : Blocks.{u,v,w}} {U V : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    (P : Presentation.{u,v,w,i,g,r,o,k,n,m} U V t)

/-- An identification of normalized inductions for a pair of corresponding occurrences. -/
def MatchesInduction (e : V.G ≃ₜ* (B.group x).X) (word : p.Word → P.N)
    (j : P.data.Occ) (y : N.Occ) : Prop :=
  let c := (B.packet p.residual).toSupport y.1
  ∃ T : (P.ind (P.source j)).act.Equiv ((R.ind p c).comp e.toMonoidHom),
    LinearMap.range (T.toLinearEquiv.toLinearMap.comp (P.embed j).toLinearMap) =
      LinearMap.range ((S c).inc y.2).toLinearMap ∧
    ∀ z f, T (P.op (P.source j) (word z) f) = R.selfMap p z c (T f)

set_option maxHeartbeats 700000 in
/-- A change of coordinates between the tower and the packet presentation.
The operator comparison is on the entire induction and the inclusions need
only have the same image after transport. -/
structure TowerModel where
  length : p.t = t
  group : V.G ≃ₜ* (B.group x).X
  source : U.packet.Occ ≃ (B.packet p.residual).Occ
  occ : P.data.Occ ≃ N.Occ
  inducing : ∀ j, (occ j).1 = source j.1
  residual : U.param.family.Full ≃+ (B.P p.residual).family.Full
  ambient : V.param.family.Full ≃+ (B.P x).family.Full
  lower : ∀ d b, U.packet.pairing d b = (B.packet p.residual).pairing (source d) (residual b)
  upper : ∀ j b, P.character j b = (B.packet x).pairing (N.matchOcc (occ j)) (ambient b)
  restrict : ∀ s, ambient (P.inc.inclusion (residual.symm
      ((B.P p.residual).family.centralRelations.mkQ s))) =
    (B.P x).family.centralRelations.mkQ (BlockProjection.pad p.keep s)
  word : p.Word → P.N
  component : ∀ z, ambient (P.s (word z)) = (B.P x).family.centralRelations.mkQ (p.component z)
  models : ∀ j, MatchesInduction R p N S P group word j (occ j)

/-- A condition on the chosen splittings at the maximal parabolics. -/
abbrev MaximalTests := ∀ {x : Key K} (p : B.Presentation x) (N : p.Counts), R.Splitting p N → Prop

/-- A one-block stage represented by local packet data, with the residual
extension formula, the generators, and the word for the unique reflection. -/
def SingleStage (H : MaximalTests R) (A : Presentation.{u,v,w,i,g,r,o,k,n,m} U V 1) : Prop :=
  A.Generated ∧ Nonempty A.Residual ∧ (∀ σ, A.perm σ = 1) ∧
    ∃ (y : Key K) (q : B.Presentation y) (M : q.Counts) (T : R.Splitting q M)
      (C : TowerModel R q M T A), R.Realizes q M ∧ C.word q.flipAll = A.refl 0 ∧ H q M T

/-- The maximal stages encountered by cutting off the last block. -/
def Tower.Covered (H : MaximalTests R) {P : Presentation.{u,v,w,i,g,r,o,k,n,m} U V t} :
    Tower P → Prop :=
  Tower.rec (motive := fun _ _ => Prop) (fun _ _ _ _ _ => True)
    (fun A => SingleStage R H A)
    (fun _ _ O _ _ _ _ _ _ ih => SingleStage R H O ∧ ih)

/-- The local splitting is the top of a tower with normalized merged GL
operators and the specified tests available at the maximal stages. -/
def HasTower (H : MaximalTests R) : Prop :=
  ∃ (E : Blocks.{u,v,w}) (U V : Level.{u,v,w,i,g,r,o,m} E)
    (P : Presentation.{u,v,w,i,g,r,o,k,n,m} U V p.t) (A : Tower P),
    Nonempty (TowerModel R p N S P) ∧ A.GLNormalization ∧ A.Covered R H

/-- Restriction and the scalar equations in the two sets of coordinates,
then reduction of the packet relation to the reflection tests. -/
def LocalTowerStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators),
    (∀ {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N)
      {E : Blocks.{u,v,w}} {U V : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
      (P : Presentation.{u,v,w,i,g,r,o,k,n,m} U V t) (C : TowerModel R p N S P),
      (R.Realizes p N → P.Restriction) ∧
        ∀ j z, P.Acts j (C.word z) ↔ R.OnSummand p N S z (C.occ j)) ∧
    ∀ H : MaximalTests R,
      (∀ {y : Key K} (q : B.Presentation y) (M : q.Counts) (T : R.Splitting q M),
        q.t = 1 → R.Realizes q M → H q M T → ∀ j, R.OnSummand q M T q.flipAll j) →
      ∀ x : Key K, (B.packet x).MultiplicityFree → R.Compatible x →
        (∀ (p : B.Presentation x) (N : p.Counts), R.Realizes p N →
          ∀ S : R.Splitting p N, HasTower.{u,v,w,i,g,r,o,a,k,n,m} R p N S H) → R.Scalar x

end Langlands.Endoscopy.CoTempered
