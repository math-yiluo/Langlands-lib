import Langlands.Endoscopy.CoTempered.BlockParameter
import Langlands.Endoscopy.CoTempered.GoodPartCoordinates
import Langlands.Endoscopy.CoTempered.SegmentParameter
import Langlands.Endoscopy.CoTempered.VirtualGamma

/-! # Character differences and the gamma quotient for the good part -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Filter _root_.Topology

universe u g r i o t v k l

/-- Transfer for the good-part coordinates. The same GL parameter is presented
by the removed half of the Arthur blocks and by the added GL multisegment. -/
def GoodPartRatioStatement : Prop :=
  SumGammaStatement.{u,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y z : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p),
    BlockTraceCatalog B → GoodPart p q → B.Presents p.residual → B.Presents q.residual →
    ∀ (C : GoodPartCoordinates D.factors T.base q z)
      (φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree)
      (R : BlockParameters B D.factors.lift),
    R.Compatible p.residual T.field₀.move →
    ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} (A : SegmentParameters S D.factors.lift)
      (d m : HalfMultisegment Λ) {b a a' : ℕ}
      (β : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) b)
      (τ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) a)
      (τ' : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) a'),
    Realizes β ((B.P p.residual).bad.map R.piece) → Realizes β (d.map A.piece) →
    A.Standard τ' (centralPart d) τ → A.Standard φ m τ →
    A.Standard D.factors.φπ₀ (m + S.positive d) τ' →
    (∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) →
    (∀ w, character (associatedArtinRep D.factors.ψ₀) w - character (associatedArtinRep C.ψ₀) w =
      character β w + character (reflect D.factors.lift β) w) ∧
    (∀ w, character D.factors.φπ₀ w - character φ w =
      character β w + character (reflect D.factors.lift β) w) ∧
    (D.factors.ratio =ᶠ[𝓝[≠] 0]
      ({D.factors with n := q.residual.G.degree, ψ₀ := C.ψ₀, φπ₀ := φ} : StarFactors).ratio) ∧
    (q.residual.G.degree = 0 → ∀ᶠ w in 𝓝[≠] 0, D.factors.ratio w = 1)

end Langlands.Endoscopy.CoTempered
