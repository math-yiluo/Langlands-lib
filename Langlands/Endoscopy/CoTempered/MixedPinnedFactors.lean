import Langlands.Endoscopy.CoTempered.MixedPinnedPrincipal
import Langlands.Endoscopy.CoTempered.MixedTerminalSquareProof
import Langlands.Endoscopy.CoTempered.MixedComparisonProof
import Langlands.Endoscopy.CoTempered.TransportMatchingProof
import Langlands.Endoscopy.CoTempered.MixedPairingProof

/-! # Mixed packet pairings from pinned factor comparisons -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u uc l t v k i g r o a m w ul n
open MixedKeyRows
namespace MixedPinnedFactors
set_option maxHeartbeats 5500000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,l} F E)
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K}
    (D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a}) (models : B.Models)

/-- Either an ordinary factor input, including the zero-degree case, or one
pinned pair of GL rows on which the source geometry has been specified. -/
inductive Input (a b : Key K) : ℂ → Prop where
  | original {β : ℂ} (h : MixedAllFactors.Input.{t,v,k,i,u,max (u+1) r,o,a,u,l}
      D (B.duality models) (fieldData F E) a b β) : Input a b β
  | pinned {nn : ℕ} {d : Fin nn → ℕ}
    {Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    {C : ChartedKeys R.σ R.square R.ψ R.c D Z a b hg M}
    {P : RowPair.{u,uc,l} R.σ R.square R.continuous R.ψ R.c Z D a b}
    {A : C.Realization P} (U : A.MatrixData models)
    (ha : D.ECR1 a) (hb : D.ECR1 b) (pr : MixedImageFactors.Projected D a) : Input a b P.β

/-- The negative side also allows the co-tempered factor at this label. -/
def Negative (I : InfinitesimalData.{t,v,k,n} B.C) (y x : Key K)
    (s : A (B.P y).I) (z : A (B.P x).I) (δ : ℂ) : Prop :=
  Input R D models (D.choice y s).neg.key (D.choice x z).neg.key δ ∨
  ∃ N : D.Negative I (B.duality models) y x s z, N.factor.beta = δ

/-- Shared implications used at every component, for either side of the split. -/
structure Lemmas : Prop where
  standardCuts : MixedSourceStandardStatement.{u,max (u+1) r}
  conjugation : MixedSourceConjugationStatement.{u,max (u+1) r}
  rays : MixedMatrixRaysStatement.{t,v,k,i,u,max (u+1) r,o,a,u,l}
  geometry : MixedSourceGeometryStatement.{t,v,k,i,u,max (u+1) r,o,a,u,l}
  projected : MixedPrincipalImage.FactorStatement.{t,v,k,i,u,max (u+1) r,o,a,u,l}
  factors : MixedImageFactorsStatement.{t,v,k,i,u,max (u+1) r,o,a,n,u,l}

variable {R D models} (h : Lemmas.{u,l,t,v,k,i,r,o,a,n})
include h

/-- Pass from the prescribed row to the projected principal identity. -/
theorem Input.image {a b : Key K} {β : ℂ} (H : Input R D models a b β) :
    MixedImageFactors.Input.{t,v,k,i,u,max (u+1) r,o,a,u,l}
      D (B.duality models) (fieldData F E) a b β := by
  cases H with
  | original H => exact .inl H
  | pinned U ha hb pr =>
    exact U.input h.standardCuts h.conjugation h.rays h.geometry terminalSquare ha hb pr

variable {I : InfinitesimalData.{t,v,k,n} B.C} {y x : Key K}
    {move : A (B.P y).I ≃+ A (B.P x).I}
    (common : MixedAllFactors.Conditions D (B.duality models) y x move)
include common

/-- Select the two signs jointly at each component. The resulting comparison
retains the prescribed relation and both signed cut identities. -/
theorem comparison (ok : A (B.P y).I → ℂ → ℂ → Prop)
    (localData : ∀ s, ∃ β δ, ok s β δ ∧
      Input R D models (D.choice y s).pos.key (D.choice x (move s)).pos.key β ∧
      Negative R D models I y x s (move s) δ) :
    ∃ T : MixedPairing.Comparison D y x, T.move = move ∧
      (∀ π, HEq (T.dual π) ((B.duality models).dual _ π)) ∧ T.sign = (B.duality models).sign _ ∧
      ∀ s, ok s (T.pos s).beta (T.neg s).beta ∧
        MixedImageFactors.Signed.{t,v,k,i,u,max (u+1) r,o,a,u,l} D (fieldData F E)
          (D.choice y s).pos (D.choice x (T.move s)).pos (T.pos s).beta (T.pos s) ∧
        MixedImageFactors.Signed.{t,v,k,i,u,max (u+1) r,o,a,u,l} D (fieldData F E)
          (D.choice y s).neg (D.choice x (T.move s)).neg (T.neg s).beta (T.neg s) := by
  choose β δ hsign hp hn using localData
  have neg : ∀ s, MixedImageFactors.NegativeInput.{t,v,k,i,u,max (u+1) r,o,a,n,u,l}
      D (B.duality models) (fieldData F E) I y x s (move s) (δ s) := by
    intro s
    rcases hn s with H | H
    · exact .inl (H.image h)
    · exact .inr H
  obtain ⟨T, ht, hd, hs, pos, neg⟩ := h.factors mixedComparison h.projected transportMatching
    D (B.duality models) (fieldData F E) I y x move β δ common (fun s => (hp s).image h) neg
  refine ⟨T, ht, hd, hs, fun s => ?_⟩
  rw [(pos s).1, (neg s).1]
  exact ⟨hsign s, pos s, neg s⟩

/-- With only the products prescribed, recover all multiplicities and the
component ratios on singleton fibres. -/
theorem pairings (ρ : A (B.P y).I → ℂ)
    (localData : ∀ s, ∃ β δ, β * δ = ρ s ∧
      Input R D models (D.choice y s).pos.key (D.choice x (move s)).pos.key β ∧
      Negative R D models I y x s (move s) δ)
    (hy : B.Paired y) (hx : B.Paired x) (ind : B.Independent x) (ecr : D.ECR2 x) :
    ∃ T : MixedPairing.Comparison D y x, T.move = move ∧
      (∀ π, HEq (T.dual π) ((B.duality models).dual _ π)) ∧ T.sign = (B.duality models).sign _ ∧
      T.beta = ρ ∧
      (∀ π, (B.packet x).multiplicity (T.dual π) = (B.packet y).multiplicity π) ∧
      ∀ (j : (B.packet y).Occ) (k : (B.packet x).Occ),
        (B.packet y).multiplicity ((B.packet y).label j) = 1 →
        (B.packet x).label k = T.dual ((B.packet y).label j) →
        ρ 0 * B.sign x k (B.P x).sArthur =
          B.sign y j (B.P y).sArthur * (B.duality models).sign _ ((B.packet y).label j) ∧
        ∀ s, B.sign x k (move s) / B.sign y j s = ρ 0 / ρ s := by
  obtain ⟨T, ht, hd, hs, labels⟩ := comparison h common (fun s β δ => β * δ = ρ s) localData
  have prod : T.beta = ρ := funext fun s => (labels s).1
  obtain ⟨mult, signs⟩ := mixedPairing D y x T hy hx ind ecr
  refine ⟨T, ht, hd, hs, prod, mult, ?_⟩
  rw [prod, ht, hs] at signs
  exact signs

end MixedPinnedFactors
end Langlands.Endoscopy.CoTempered
