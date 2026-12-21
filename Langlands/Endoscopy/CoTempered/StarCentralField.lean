import Langlands.Endoscopy.CoTempered.StarField
import Langlands.Endoscopy.CoTempered.StarSelect

/-! # Tempered packet at the center of the highly non-tempered standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure
universe u g r i o t v k l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} {Λ : Type l}

/-- Packet splitting for the central induction when the Arthur length is odd.
The block is specified by its character on the full Arthur source. -/
structure StarCentralModel (M : StarFieldModels P B) (S : StandardModules.{g,r,l} Λ)
    (ρ : Λ) (x : Key K) (b : B.C.Block) (y : Key K) (d : (B.packet y).Occ) where
  z : Key K
  same : x.G.SameFamily z.G
  temp : z.G.Tempered z.ψ
  sign : M.sign (B.P x).group = M.sign (B.P z).group
  block : ∃ c ∈ (B.P z).blocks, ∀ w t a, Matrix.trace ((M.rep c).val ((w,t),a)).val =
    Matrix.trace ((M.first b).val (w,t)).val
  group : ∀ H, S.Induced H (B.group y) {HalfSegment.central ρ 1} → H = B.group z
  split : ∀ L : S.Induced (B.group z) (B.group y) {HalfSegment.central ρ 1},
    ∃ (J : Type o) (_ : Fintype J) (f : J → (B.packet z).Occ),
    Nonempty (Summands (L.ind ((B.packet y).label d))
      (fun j => ((B.group z).model ((B.packet z).label (f j))).representation))

/-- Every permitted tempered tail is represented on an actual packet, with
its ordinary parameter and, in the odd good case, its marked generator. -/
def StarCentralFieldStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    (A : StarInducing.{u,g,r,i,o,t,v,k} p) (M : StarFieldModels (A.F.place A.base) B),
    A.F.a = 1 → HEq A.F.δ (M.first (p.gl A.j)) →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (y : Key K) (d : (B.packet y).Occ),
      x.G.SameFamily y.G → y.G.Tempered y.ψ →
      (Odd A.F.b.val → Nonempty (StarCentralModel M S ρ x (p.gl A.j) y d)) →
      ∀ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}),
        S.HNTTempered ρ A.F.a A.F.b ((B.packet y).label d) τ →
        ∃ (z : Key K) (c : (B.packet z).Occ),
          (⟨H,τ⟩ : Σ L : LocalGroup.{g}, L.Irr.{g,r}) = ⟨B.group z,(B.packet z).label c⟩ ∧
          Nonempty (StarTempered A z)

end Langlands.Endoscopy.CoTempered
