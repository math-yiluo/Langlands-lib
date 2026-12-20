import Langlands.Endoscopy.CoTempered.MixedPairing
import Langlands.Endoscopy.CoTempered.MixedCross
import Langlands.Endoscopy.CoTempered.MixedTransition
import Langlands.Endoscopy.GLTwist

/-! The restricted comparison of AGIKMS Corollary 4.5.3 for the smaller mixed packet. -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u t v w i g r o a l
namespace MixedSign
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
  {n : ℕ} {d : Fin n → ℕ}
  (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n)

/-- Inverse of the modified gamma product at the distinguished crossing. -/
def normalizer (A : ARep nonarchimedean (weilSubgroup F E) (d k)) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.univ.erase k,
    MixedCross.gamma ψ μ (swapRep (X j)) (MixedCross.conjRep lift A) z)⁻¹

/-- Smooth representations of the general linear group in the total block dimension. -/
abbrev Space (F : PadicField.{u} p) (E : Extension F) (N : ℕ) :=
  letI := (fieldData F E).topology
  SmoothRep.{0,u,l} ℂ (GeneralLinear N E.field)

/-- The two normalized intertwining families on one general linear group.
A common nonzero constant in the scalar normalizations cancels from naturality. -/
structure Operators (β : ℂ) where
  σ : E.field ≃ₐ[F.Carrier] E.field
  sq : σ * σ = 1
  base : σ = 1 ↔ lift = none
  sub : Space.{u,l} F E (∑ j, d j)
  middle : Space.{u,l} F E (∑ j, d j)
  quot : Space.{u,l} F E (∑ j, d j)
  seq : letI := (fieldData F E).topology
        MixedTransition.Extension sub.representation middle.representation quot.representation
  compare : MixedTransition.Comparison seq (glTwist σ (∑ j, d j) sq) (MixedCross.sign lift X) β
    (normalizer lift ψ μ X k (swapRep (X k)))
    (normalizer lift ψ μ X k (diagonalA (X k)))
  regular : ∀ᶠ z in 𝓝[≠] (0 : ℂ), normalizer lift ψ μ X k (swapRep (X k)) z ≠ 0
end MixedSign

/-- In the one-block comparison, the factor on the minus side is tempered.
The two operator comparisons concern the whole and the plus side. -/
def MixedSignStatement : Prop :=
  MixedTransitionStatement.{u,l,l,l} → MixedCrossStatement.{u} →
  MixedPairingStatement.{t,v,w,i,g,r,o,a} →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {m : ℕ} {d : Fin (m + 1) → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin m) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k.castSucc → TemperedA (X j)) →
    ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
      {B : PacketTable.{t,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B)
      (x y : Key K) (T : MixedPairing.Comparison D x y) (s : A (B.P x).I),
      B.Paired x → B.Paired y → B.Independent y → D.ECR2 y →
      let P : ∀ j : Fin m, ARep nonarchimedean (weilSubgroup F E) (d j.castSucc) :=
        fun j => X j.castSucc
      let L := X (Fin.last m)
      let rm := MixedCross.sign lift (d := fun _ : Fin 1 => d (Fin.last m)) (fun _ => L)
      (T.neg s).beta = rm →
      ∀ (_whole : MixedSign.Operators.{u,l} lift ψ μ X k.castSucc (T.beta 0))
        (_plus : MixedSign.Operators.{u,l} lift ψ μ (d := fun j => d j.castSucc) P k (T.pos s).beta)
        (j : (B.packet x).Occ) (b : (B.packet y).Occ),
        (B.packet x).multiplicity ((B.packet x).label j) = 1 →
        (B.packet y).label b = T.dual ((B.packet x).label j) →
        ExtendsAtZero (fun z => MixedCross.sign lift X /
          (MixedCross.sign lift (d := fun j => d j.castSucc) P * rm) *
            MixedCross.ratio lift ψ μ (X k.castSucc) L z)
          (B.sign y b (T.move s) / B.sign x j s)

end Langlands.Endoscopy.CoTempered
