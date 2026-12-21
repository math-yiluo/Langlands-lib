import Langlands.Endoscopy.Classification.EndoscopicOrientedSigns
import Langlands.Endoscopy.Classification.OrderedLevi

/-! # Ordered Levi signs at a packet representative -/

noncomputable section

namespace Langlands.Endoscopy

/-- A change of coordinates on the two sets of parabolics, with a separate
bijection on every row. The two factor equivalences respect their order. -/
structure LeviSubdivision.Rows.Relabel {P Q R P' Q' R' : Type}
    (Y : LeviSubdivision.Rows.{0,0,0} P (Q × R))
    (Z : LeviSubdivision.Rows.{0,0,0} P' (Q' × R')) where
  source : P ≃ P'
  pos : Q ≃ Q'
  neg : R ≃ R'
  weyl : ∀ p, Y.Weyl p ≃ Z.Weyl (source p)
  target : ∀ p w, (pos.prodCongr neg) (Y.target p w) = Z.target (source p) (weyl p w)
  ambient : ∀ p, Y.ambient p = Z.ambient (source p)
  endoscopic : ∀ j, Y.endoscopic j = Z.endoscopic ((pos.prodCongr neg) j)

namespace Classification
open Packet EndoscopicWeyl.Oriented
open scoped Classical
universe u v w i g r o a

namespace Index
variable {Q : Type*}

/-- The rank used for the ambient component or either connected factor.
On an outer even orthogonal component the fixed rank is `n - 1`. -/
def rowRank (G : Index Q) (outer : Bool) : ℕ :=
  match G with
  | .evenO n none _ => if outer then n - 1 else n
  | .evenO n (some _) _ => n - 1
  | _ => G.degree / 2

/-- Only the connected component in split even type uses type D rows. -/
def rowD (G : Index Q) (outer : Bool) : Bool :=
  match G with
  | .evenO _ none _ => !outer
  | _ => false

abbrev RowParabolic (G : Index Q) (outer : Bool) :=
  Parabolic (G.rowD outer) (G.rowRank outer)

end Index

namespace PacketTable.Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I)

/-- The even orthogonal inner case requires the ordered factors to be even
orthogonal and their discriminant characters to multiply to the ambient one. -/
def InnerDiscriminants : Prop :=
  s ∈ (B.P x).family.plus →
    ∀ n η h, x.G = .evenO n η h →
      ∃ p ηp hp m ηm hm,
        (D.choice x s).pos.key.G = .evenO p ηp hp ∧
        (D.choice x s).neg.key.G = .evenO m ηm hm ∧
        discriminant η = discriminant ηp * discriminant ηm

/-- The determinant flag affects only the even orthogonal row convention.
The two targets use connected tests. -/
def packetRows :
    LeviSubdivision.Rows.{0,0,0} (x.G.RowParabolic (decide (s ∉ (B.P x).family.plus)))
      ((D.choice x s).pos.key.G.RowParabolic false ×
        (D.choice x s).neg.key.G.RowParabolic false) :=
  let outer := decide (s ∉ (B.P x).family.plus)
  let p := (D.choice x s).pos.key.G
  let m := (D.choice x s).neg.key.G
  rows (x.G.rowD outer) (p.rowD false) (m.rowD false)
    (x.G.rowRank outer) (p.rowRank false) (m.rowRank false)

end PacketTable.Transfers

/-- Split dimension signs for the actual ordered indices and for any
ordered cuts identified with these rows. -/
def OrderedPacketSignsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I), D.InnerDiscriminants x s →
      (D.packetRows x s).Signs ∧
      ∀ Y : D.OrderedCuts x s, Y.rows.Relabel (D.packetRows x s) → Y.rows.Signs

end Classification
end Langlands.Endoscopy
