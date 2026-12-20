import Langlands.Endoscopy.CoTempered.MixedAction
import Langlands.Endoscopy.CoTempered.MixedRank
import Langlands.Endoscopy.CoTempered.MixedSign
import Langlands.Endoscopy.CoTempered.LocalHalving

/-! # The split at a marked occurrence of the smaller mixed packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.Classification Packet ECR MixedReplacement
open PacketTable.Transfers.Operators
open scoped Classical

universe u t v w i g r o a l z
namespace MixedSplit
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (lift : Option (QuadraticWeilLift F E))
  {dA dG : ℕ} (A₀ : ARep nonarchimedean (weilSubgroup F E) dA)
  (G : ARep nonarchimedean (weilSubgroup F E) dG)

/-- The hatted family, with the mixed block at `k.castSucc` and the copy
of the GL block cut off by the endoscopic split at the last index. -/
structure Family where
  base : lift = none → E = baseExtension F
  m : ℕ
  d : Fin (m + 1) → ℕ
  X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)
  k : Fin m
  mixedDim : d k.castSucc = dA
  mixed : HEq (X k.castSucc) A₀
  glDim : d (Fin.last m) = dG
  gl : HEq (X (Fin.last m)) G
  ε : ℂ
  parity : ∀ j, HasParity (match lift with
    | none => ConjugationData.untwisted _
    | some s => s.aData) (X j).val ε
  temp : ∀ j, j ≠ k.castSucc → TemperedA (X j)

variable (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
  {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B}
  {x y : Key K}

/-- The two normalized twisted comparisons and the tempered minus factor.
The comparison goes from the hatted key `y` to the unhatted key `x`. -/
structure Normalizations (Y : Family lift A₀ G) (T : MixedPairing.Comparison D y x)
    (s : A (B.P y).I) where
  whole : MixedSign.Operators.{u,l} lift ψ μ Y.X Y.k.castSucc (T.beta 0)
  plus : MixedSign.Operators.{u,l} lift ψ μ (d := fun j : Fin Y.m => Y.d j.castSucc)
    (fun j => Y.X j.castSucc) Y.k (T.pos s).beta
  minus : (T.neg s).beta = MixedCross.sign lift (d := fun _ : Fin 1 => Y.d (Fin.last Y.m))
    (fun _ => Y.X (Fin.last Y.m))
end MixedSplit

/-- The same marked summand determines the scalar of the smaller action,
the inner tempered label of the dual head and the two signs in the comparison. -/
def MixedSplitStatement : Prop :=
  MixedSignStatement.{u,t,v,w,i,g,r,o,a,l} → MixedTransitionStatement.{u,l,l,l} →
  MixedCrossStatement.{u} → MixedPairingStatement.{t,v,w,i,g,r,o,a} → MixedRankStatement.{u,z} →
  MixedActionStatement.{t,v,w,i,g,r,o,a,z} → MixedHeadStatement.{t,v,w,i,g,r,o,a,z} →
  MixedRealizationStatement.{t,v,w,i,g,r,o,a,z} →
  MixedAubertStatement.{t,v,w,i,g,r,o,z,i,o,o,o,o} →
  FiniteActionOrderStatement.{t,v,w,i,g,r,o,a,i} → ActsOfALIRStatement.{t,v,w,i,g,r,o,a} →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {dA dG : ℕ} (A₀ : ARep nonarchimedean (weilSubgroup F E) dA)
    (G : ARep nonarchimedean (weilSubgroup F E) dG) (Y : MixedSplit.Family lift A₀ G)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x y b : Key K} (P : B.Presentation x) (N : P.Counts)
    (Q : B.Presentation y) (H : Q.Counts) (h : B.Presentation b) (L : h.Counts)
    {Z : Type z} [DecidableEq Z] (M : MixedBlocks Z) (C : MixedAction R P N Q H h L M)
    (_diag : MixedRank.Diagonal lift Y.X M) (T : MixedPairing.Comparison D y x)
    (s : A (B.P y).I) (_ops : MixedSplit.Normalizations.{u,t,v,w,i,g,r,o,a,l} lift A₀ G ψ μ Y T s),
    B.Paired y → T.move s = P.component P.flipAll →
    ∀ (j : N.Occ) (i₀ : (B.packet h.residual).Occ),
      C.J.residual ((B.packet P.residual).label j.1) = C.F.quotient i₀ →
      T.dual (C.J.ambient ((B.packet x).label (N.matchOcc j))) = (B.packet x).label (N.matchOcc j) →
      R.Acts P N ∧ ∃ l₀ : L.Summand ((B.packet h.residual).label i₀),
        C.J.ambient ((B.packet x).label (N.matchOcc j)) = C.V.quotient (L.matchOcc ⟨i₀,l₀⟩) ∧
        ExtendsAtZero (fun z => correction (natBlocks (M.extend M.diagonal)) M.gl.1 M.gl.2.val *
            MixedCross.ratio lift ψ μ A₀ G z)
          (B.sign x (N.matchOcc j) (P.component P.flipAll) /
            B.sign b (L.matchOcc ⟨i₀,l₀⟩) (C.U.erase s))

end Langlands.Endoscopy.CoTempered
