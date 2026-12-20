import Langlands.Endoscopy.CoTempered.BadParameter
import Langlands.Endoscopy.CoTempered.StarRealization

/-! # The inducing parameter when the good part has degree zero -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Filter _root_.Topology

universe u g r i o t v k l

/-- The original two inducing parameters agree up to equivalence when no
positive degree remains. This includes the split orthogonal plane, where a
smaller presentation by a single line over degree zero may be unavailable. -/
def EmptyGoodParameterStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p)
    (R : BlockParameters B D.factors.lift),
    B.Presents p.residual → R.Compatible p.residual T.field₀.move →
    B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 →
    ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} (A : SegmentParameters S D.factors.lift)
      (L : B.C.Block → HalfMultisegment Λ) {b : ℕ} {d : HalfMultisegment Λ}
      (_G : S.GLModel b d) (m : HalfMultisegment Λ) (y : Key K)
      (e : y.G.Weil ≃ₜ* ↥(weilSubgroup D.factors.F D.factors.E))
      (τ' : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) y.G.degree)
      (u : HalfSegment Λ → B.C.Block),
    d = (B.P p.residual).bad.bind L → A.Twists →
    (∀ j ∈ (B.P p.residual).bad, R.String A j (L j)) →
    B.Presents y → R.Compatible y e → BlockParameters.AtKey y e τ' →
    (centralPart d).map u + (centralPart d).map (B.C.dualConj ∘ u) ≤ (B.P y).blocks →
    (∀ s ∈ centralPart d, ∀ w, character (R.piece (u s)).2 w = character (A.rep s) w) →
    A.Standard D.factors.φπ₀ (m + S.positive d) τ' →
    (∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) →
    D.factors.n = b + b ∧
    lClassOf (associatedArtinRep D.factors.ψ₀) = lClassOf D.factors.φπ₀ ∧
    ∀ᶠ w in 𝓝[≠] 0, D.factors.ratio w = 1

end Langlands.Endoscopy.CoTempered
