import Langlands.Endoscopy.CoTempered.GoodPartRatio
import Langlands.Endoscopy.CoTempered.BlockParameterProof
import Langlands.Endoscopy.CoTempered.SegmentParameterProof
import Langlands.Endoscopy.CoTempered.VirtualGammaProof

/-! # Removing the same character in the numerator and denominator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Filter _root_.Topology

universe u g r i o t v k l

private theorem ratio_eq (X : StarFactors.{u}) :
    X.ratio = tensorGammaRatio.{u,u} (associatedArtinRep X.conjugateGL)
      (associatedArtinRep X.ψ₀) X.φπ₀ X.ψE X.μ := by
  funext w
  simp only [StarFactors.ratio, tensorGammaRatio, StarFactors.numerator, StarFactors.denominator]

private theorem ratio_update (X : StarFactors.{u}) {n : ℕ}
    (ψ : ARep nonarchimedean (weilSubgroup X.F X.E) n)
    (φ : LRep nonarchimedean (weilSubgroup X.F X.E) n) :
    ({X with n := n, ψ₀ := ψ, φπ₀ := φ} : StarFactors).ratio =
    tensorGammaRatio.{u,u} (associatedArtinRep X.conjugateGL) (associatedArtinRep ψ) φ X.ψE X.μ := by
  have hg : ({X with n := n, ψ₀ := ψ, φπ₀ := φ} : StarFactors).conjugateGL = X.conjugateGL := by
    cases X with
    | mk _ _ _ lift => cases lift <;> rfl
  rw [ratio_eq, hg]

private theorem ratio_transfer (hγ : SumGammaStatement.{u,u}) (X : StarFactors.{u}) {n : ℕ}
    (ψ : ARep nonarchimedean (weilSubgroup X.F X.E) n)
    (φ : LRep nonarchimedean (weilSubgroup X.F X.E) n)
    (hs : ∀ {b : ℕ} (σ : LRep nonarchimedean (weilSubgroup X.F X.E) b),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation)
    (hv : ∀ w, character (associatedArtinRep X.ψ₀) w - character (associatedArtinRep ψ) w =
      character X.φπ₀ w - character φ w) :
    (X.ratio =ᶠ[𝓝[≠] 0] ({X with n := n, ψ₀ := ψ, φπ₀ := φ} : StarFactors).ratio) ∧
    (n = 0 → ∀ᶠ w in 𝓝[≠] 0, X.ratio w = 1) := by
  have h := virtualGamma hγ X.F X.E hs (associatedArtinRep X.conjugateGL)
    (associatedArtinRep X.ψ₀) X.φπ₀ (associatedArtinRep ψ) φ hv X.ψE X.μ 0
  rw [ratio_update X ψ φ, ratio_eq X]
  exact h

theorem BlockParameters.compatible_of_subset {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}
    {X : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup X.F}
    (e : StarCoordinates X x.G base) (f : StarCoordinates X y.G base)
    (cat : BlockTraceCatalog B) (R : BlockParameters B X.lift) (hc : R.Compatible x e.move)
    (sub : ∀ j ∈ (B.P y).blocks, j ∈ (B.P x).blocks) : R.Compatible y f.move := by
  intro j hj w u v
  let w' := e.move.symm (f.move w)
  have he : e.move w' = f.move w := e.move.apply_symm_apply _
  have hw : ground y.G w = ground x.G w' := by
    apply base.injective
    rw [← f.agrees, ← e.agrees, he]
  rw [(cat y x j j).mp rfl _ _ hw, hc j (sub j hj), he]

theorem GoodPart.numerator {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y z : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} (h : GoodPart p q)
    (T : StarKeyData D B p) (cat : BlockTraceCatalog B)
    (hx : B.Presents p.residual) (hy : B.Presents q.residual)
    (C : GoodPartCoordinates D.factors T.base q z) (R : BlockParameters B D.factors.lift)
    (hc : R.Compatible p.residual T.field₀.move) {b : ℕ}
    {β : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) b}
    (hB : Realizes β ((B.P p.residual).bad.map R.piece)) :
    ∀ w, character (associatedArtinRep D.factors.ψ₀) w - character (associatedArtinRep C.ψ₀) w =
      character β w + character (reflect D.factors.lift β) w := by
  have blocks : (B.P p.residual).blocks = (B.P p.residual).bad + (B.P q.residual).blocks +
      (B.P p.residual).bad.map B.C.dualConj := by
    rw [h.part]
    rfl
  have hc' : R.Compatible q.residual C.field₀.move := by
    apply R.compatible_of_subset T.field₀ C.field₀ cat hc
    intro j hj
    rw [blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hj)))
  have hψ : BlockParameters.AtKey p.residual T.field₀.move
      (associatedArtinRep D.factors.ψ₀) := by
    obtain ⟨ψ, hψ, htr⟩ := T.inducingParam
    exact ⟨ψ, hψ, fun w u => htr w u ((artinNorm D.factors.F D.factors.E).diagonal
      (T.field₀.move w))⟩
  have hψ' : BlockParameters.AtKey q.residual C.field₀.move (associatedArtinRep C.ψ₀) := by
    obtain ⟨ψ, hψ, htr⟩ := C.inducingParam
    exact ⟨ψ, hψ, fun w u => htr w u ((artinNorm D.factors.F D.factors.E).diagonal
      (C.field₀.move w))⟩
  exact blockParameter R p.residual q.residual T.field₀.move C.field₀.move
    (B.P p.residual).bad (associatedArtinRep D.factors.ψ₀) (associatedArtinRep C.ψ₀) β
    hx hy hc hc' hψ hψ' blocks hB

theorem goodPartRatio : GoodPartRatioStatement.{u,g,r,i,o,t,v,k,l} := by
  intro hγ V _ _ K B x y z p q D T cat h hx hy C φ R hc Λ S A d m b a a' β τ τ'
    hB hA hτ hφ hπ hs
  have num := h.numerator T cat hx hy C R hc hB
  have den := segmentParameter A d m β τ τ' φ D.factors.φπ₀ hA hτ hφ hπ
  refine ⟨num, den, ?_⟩
  exact ratio_transfer hγ D.factors C.ψ₀ φ hs (fun w => (num w).trans (den w).symm)

end Langlands.Endoscopy.CoTempered
