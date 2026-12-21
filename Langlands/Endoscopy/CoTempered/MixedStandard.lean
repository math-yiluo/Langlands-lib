import Langlands.Endoscopy.CoTempered.MixedExpansion
import Langlands.Endoscopy.CoTempered.StarPacketFamily
import Langlands.Endoscopy.CoTempered.InitialFamilyPresents
import Langlands.Endoscopy.ECR.NegativeHalfSegment

/-! # The standard modules of the inducing members in case (4c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure StandardParameter ECR ECR.NegativePacking
open scoped Classical
universe u g r i o w t v k a l s y z
namespace MixedStandard

variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {q : W → ℕ → ℂ}
    (C : StarChain φ q)

/-- The number of steps after the bottom exponent. -/
def steps : ℕ := (C.t - C.d) / 2

/-- Multiplicities for the negative string after taking the derivative of
order one less than the bottom multiplicity. -/
def count (j : ℕ) : ℕ := if j = 0 then C.m - 1 else if j ≤ steps C then 1 else 0

/-- The positive segment opposite to the first `j+1` factors on the negative line. -/
def seg {Λ : Type l} (b : Λ) (j : ℕ) : HalfSegment Λ := interval b ((C.d : ℤ) - 1) j

/-- Ordinary labels of the segment and its conjugate dual on the selected line. -/
def label {Λ : Type l} (op : Bool) (d : HalfSegment Λ) : W × ℤ × ℕ+ :=
  (C.ρ, if op then -d.mid else d.mid, d.len)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀)

/-- Data for recovering the standard module by transposing the negative
factors and comparing the opposite induction with an ordered quotient. -/
structure Packing (b : Λ) (G : LocalGroup.{g}) (π : G.Irr.{g,r})
    (m : HalfMultisegment Λ) (τ : c.mark.hnt.K₀.Irr.{g,r}) where
  smaller : S.IsStandardModule π m τ
  D : Family.{g,s} c.X.D.inducing.group
  exchange : Transpositions D
  maximal : ∀ j l, ¬ Occurs (c.X.D.inducing.packet.label c.X.D.inducing.occ) (D 0 ((j+1,j+1) :: l))
  embeds : Occurs (c.X.D.inducing.packet.label c.X.D.inducing.occ) (D 0 (word (count C) (steps C+1)))
  allowed : ℝ → Prop
  stop : Residual (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (D (negativeSegments id (steps C) (count C)) []) (steps C) (count C) allowed
  removed : List (HalfSegment Λ)
  rest : List (HalfSegment Λ)
  factors : (removed : Multiset (HalfSegment Λ)) = negativeSegments (seg C b) (steps C) (count C)
  tail : (rest : Multiset (HalfSegment Λ)) = m
  comp : Comparison.{g,r,s,y,z,l} (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (D (negativeSegments id (steps C) (count C)) []) (halfLine b)
    ((((C.d : ℤ) - 1 : ℤ) : ℝ) / 2) allowed removed rest
  models : ∀ l : List (HalfSegment Λ), (l : Multiset (HalfSegment Λ)) = ↑(removed ++ rest) →
    (halfLine b).Ordered l → Nonempty (NegativePacking.Realizes S c.X.D.inducing.group c.mark.hnt.K₀ τ comp.C l)
  unique : ∀ (m₁ m₂ : HalfMultisegment Λ) (τ₁ τ₂ : c.mark.hnt.K₀.Irr.{g,r}),
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) m₁ τ₁ →
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) m₂ τ₂ → m₁ = m₂ ∧ τ₁ = τ₂

/-- Use the segment models of the original ordinary parameter. -/
def piece (d : HalfSegment Λ) : Piece c.X.D.factors.F c.X.D.factors.E :=
  ⟨_, c.mark.ordinary.segment d⟩

/-- Coordinates for the ordinary parameter of the smaller induction. Only
segments on the removed string need comparison with the chosen Weil basis. -/
structure Coordinates (b : Λ) (m : HalfMultisegment Λ) (τ : c.mark.hnt.K₀.Irr.{g,r})
    {n : ℕ} (π' : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n)
    {dim : W → ℕ} (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (dim j))
    (Δ : Multiset (W × ℤ × ℕ)) where
  tail : c.mark.hnt.K₀.Irr.{g,r} → Piece c.X.D.factors.F c.X.D.factors.E
  current : tail c.mark.hnt.τ₀ = ⟨_,c.mark.ordinary.φ⟩
  smaller : StandardParameter.Realizes π' (tail τ ::ₘ paired c.X.D.factors.lift (m.map (piece c)))
  shape : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E π' ρ Δ
  direct : ∀ j, j ≤ steps C → SimConj (pieceValue (piece c (seg C b j)))
    (shapeBlock _ _ ρ (label C false (seg C b j)))
  reflected : ∀ j, j ≤ steps C → SimConj
    (pieceValue ⟨(piece c (seg C b j)).1,reflect c.X.D.factors.lift (piece c (seg C b j)).2⟩)
    (shapeBlock _ _ ρ (label C true (seg C b j)))

end MixedStandard
open MixedStandard

/-- Corollary C.5.2 at the actual multiplicities of case (4c). The tempered
base and the allowed highly non-tempered tail persist, and the original
ordinary parameter has the shape used in the mixed expansion. -/
def MixedStandardStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    ∀ (b : Λ) (G : LocalGroup.{g}) (π : G.Irr.{g,r}) (m : HalfMultisegment Λ)
    (τ : c.mark.hnt.K₀.Irr.{g,r}) (_ : Packing.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C b G π m τ)
    {n : ℕ} (π' : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n)
    {dim : W → ℕ} (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (dim j))
    (Δ : Multiset (W × ℤ × ℕ)) (_ : Coordinates c C b m τ π' ρ Δ),
    c.mark.hnt.τ₀ = τ ∧
    c.mark.hnt.m₀ = m + (Multiset.replicate (C.m - 2) (seg C b 0) + {seg C b (steps C)}) ∧
    S.HNTTempered c.mark.ρ c.X.D.factors.a c.X.D.factors.b τ
      (c.X.D.residual.packet.label c.X.D.residual.occ) ∧
    StandardParameter.Realizes π' (⟨_,c.mark.ordinary.φ⟩ ::ₘ paired c.X.D.factors.lift (m.map (piece c))) ∧
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E c.X.D.factors.φπ₀ ρ (MixedGamma.extendC C Δ)

#check MixedStandardStatement
end Langlands.Endoscopy.CoTempered
