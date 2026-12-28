import Langlands.Endoscopy.TwistedTransferFactor.EmbeddingSide
import Langlands.Endoscopy.TwistedTransferFactor.ChiVariation

/-! # Cancellation for changes of embedding ratios on a common quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor Principal
open LocalDuality CentreLattice CentralPairing
attribute [local instance] pointsTopology
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ}
  {pair : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)}

/-- The old and new representatives restrict to inverse embedding ratios at each
match. The geometric point projects to the quotient of the two point images. -/
structure EmbeddingChange (L R : EmbeddingSide art pair) (p : PairingTerm F)
    (P P' T T' : RootProduct F) where
  Q : CommGroupScheme (Spec (CommRingCat.of F))
  D : RelativeQuotient p Q pair
  f : L.U ⟶ Q
  g : R.U ⟶ Q
  l : p.Sdual →* L.B
  r : p.Sdual →* R.B
  leftMap : L.Compatible D f l
  rightMap : R.Compatible D g r
  projected : D.project.push p.geometric = (1, RelativeQuotient.extend Q (L.point f / R.point g))
  y : (WeilSide F → p.Sdual) × p.Udual
  cycle : p.Y.IsCycle y
  fixed : y.2 = p.dual.2
  left : L.Realizes P (l ∘ p.dual.1)
  left' : L.Realizes P' (l ∘ y.1)
  right : R.Realizes T (r ∘ p.dual.1)
  right' : R.Realizes T' (r ∘ y.1)
  range : ∀ w, y.1 w / p.dual.1 w ∈ D.includeDual.f₀.range
  top : TopologicalSpace p.Sdual
  groupTop : @IsTopologicalGroup p.Sdual top _
  embedding : letI := top; Topology.IsEmbedding D.includeDual.f₀
  continuous : letI := top; Continuous p.dual.1
  continuous' : letI := top; Continuous y.1

variable {X : Type v}

/-- Replace the second products and dual cycles, keeping the splitting terms,
geometric cycles and pairing maps unchanged. -/
def EmbeddingChange.updated (S : X → EmbeddingSide art pair) (A : RelativeTerms F X)
    (P : X → RootProduct F) (C : ∀ x y, EmbeddingChange (S x) (S y) (A.data.cycles x y)
      (A.data.roots x) (P x) (A.data.roots y) (P y)) : RelativeTerms F X where
  splitting := A.splitting
  data := ⟨P, fun x y => { A.data.cycles x y with dual := (C x y).y, dual_cycle := (C x y).cycle }⟩

/-- With comparison ratios from the embeddings at each match, the two corrected
products are unchanged, while the old product acquires the square of the change of II. -/
def EmbeddingCancellationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ}
    {pair : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)},
    Toral.IsTorusCorrespondence F (AlgebraicClosure F) (weilProjection F) art pair →
    ∀ {X : Type v} (S : X → EmbeddingSide art pair) (A : RelativeTerms F X)
      (P : X → RootProduct F) (C : ∀ x y, EmbeddingChange (S x) (S y) (A.data.cycles x y)
        (A.data.roots x) (P x) (A.data.roots y) (P y)),
    let B := EmbeddingChange.updated S A P C
    let m := fun x => B.II x / A.II x
    (∀ x y, B.III x y / A.III x y = m x / m y) ∧
    (∀ n, B.relative n = A.relative n ∧ (∀ iv, B.rawRelative n iv = A.rawRelative n iv) ∧
      ∀ Δ, IsAbsolute B n Δ ↔ IsAbsolute A n Δ) ∧
    (∀ k x y, uncorrected B k x y / uncorrected A k x y = (m x / m y) ^ 2) ∧
    (∀ k, uncorrected B k = uncorrected A k ↔ ∀ x y, (m x / m y) ^ 2 = 1)

end Langlands.Endoscopy.TwistedTransferFactor
