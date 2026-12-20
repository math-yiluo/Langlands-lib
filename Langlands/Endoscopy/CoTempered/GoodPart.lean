import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Retaining the distinguished GL block when deleting bad pairs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) {x y : Key K}

/-- Agreement on all matching good generators. The indices can be numbered
independently, including among repeated copies of a block. -/
def SamePairing (x y : Key K) (d : (B.packet x).Occ) (c : (B.packet y).Occ) : Prop :=
  ∀ j k, (B.P x).block j = (B.P y).block k → B.sign x d (e j) = B.sign y c (e k)

/-- The deleted summands have the other types. Some other-type blocks can
remain, for example the two copies of the distinguished GL block. -/
structure DeletesBad (x y : Key K) : Prop where
  parity : ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P y).group b
  remove : ∃ R, (B.P x).blocks = (B.P y).blocks + R ∧ ∀ b ∈ R, ¬ B.C.goodType (B.P x).group b

variable {B}

/-- The same single block on both sides. Only the inducing classical
parameter is replaced by its good part. -/
structure GoodPart (p : B.Presentation x) (q : B.Presentation y) : Prop where
  one : p.t = 1
  one' : q.t = 1
  block : ∀ j k, p.gl j = q.gl k
  part : (B.P q.residual).blocks = Finset.univ.val.map (B.P p.residual).block
  compatible : ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P p.residual).group b
  ambient : ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P y).group b
  inducing : ∀ b, B.C.goodType (B.P p.residual).group b ↔ B.C.goodType (B.P q.residual).group b

/-- Component identification, occurrence transport and compatibility with
actual summand splittings in the two maximal inductions. -/
def GoodPartStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K),
  (∀ {x y : Key K}, DeletesBad B x y →
    y.G.degree ≤ x.G.degree ∧
    (∃ f : (B.P y).family.Full ≃+ (B.P x).family.Full,
      ∀ j k, (B.P x).block j = (B.P y).block k →
        f ((B.P y).family.gen k) = (B.P x).family.gen j) ∧
    (B.PairingBijection y → ∀ d, ∃! c, SamePairing B x y d c)) ∧
  ∀ {x y : Key K} (p : B.Presentation x) (q : B.Presentation y), GoodPart p q →
    (B.P q.residual).bad = 0 ∧ DeletesBad B p.residual q.residual ∧ DeletesBad B x y ∧
    ∀ {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)
      (N : p.Counts) (M : q.Counts), R.Realizes p N → R.Realizes q M →
      B.PairingBijection y → ∀ j : N.Occ, ∃! k : M.Occ,
        SamePairing B x y (N.matchOcc j) (M.matchOcc k) ∧
          SamePairing B p.residual q.residual j.1 k.1

end Langlands.Endoscopy.CoTempered
