import Langlands.Endoscopy.CoTempered.InitialChart
import Langlands.Endoscopy.CoTempered.InitialLevi

/-! # Connected multiplicity comparisons on a pair of table Levis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open GeneralLinear Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing
open scoped Classical CategoryTheory.MonObj

universe t v k i g r o u
set_option maxHeartbeats 3000000

namespace InitialChart.Match
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {m : ℕ} {D : LocalGroup.RationalChart F} {e : D.X ≃ₜ* (B.Y.group H).X}
    {J : Finset D.Roots} {P : TableLevi B E H H' m} (h : Match D e J P)

/-- Product coordinates of a rational Levi element. -/
def coords (x : levi D.i D.ν J) := P.equiv (GroupTransport.subgroupEquiv e h.lev x)

/-- Only one calculation with the unadjusted Levi operator, on the tensor before
conjugation. -/
def Image (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) (τ τ' : B.S.Irr H') : Prop :=
  let DL := canonicalRationalLeviAlternatingOperator.{g,r} D.reductive D.i D.ν D.maximal
    D.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength J
  ∀ (ha : (h.datum Y τ).HasFiniteLength) (hb : (h.datum Y τ').HasFiniteLength),
    DL (ofRepresentation (h.datum Y τ) ha) = ofRepresentation (h.datum Y τ') hb ∨
    DL (ofRepresentation (h.datum Y τ) ha) = -ofRepresentation (h.datum Y τ') hb
end InitialChart.Match

/-- A signed tensor identity on the source Levi controls induction there. For Jacquet
restriction one also has to identify the two factors after Weyl conjugation. -/
def InitialConnectedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {m : ℕ} (D : LocalGroup.RationalChart F) (e : D.X ≃ₜ* (B.Y.group H).X)
    (hc : ∀ x, x ∈ (B.Y.group H).identity) (J : Finset D.Roots) [Fintype (Weyl D.i)],
    let cs := canonicalCoxeterSystem D.reductive D.i D.maximal D.ν D.generic
    ∀ (n : Group.RelativeWeyl.normalizer (torusPoints D.i))
      (hn : QuotientGroup.mk n = longestRep cs J),
      let J' := associatedSubset cs J
      let f := conjugationEquiv (n : D.X) (conjugationMembership_of_map_eq _
        (canonicalAssociatedLeviConjugation D.reductive D.i D.maximal D.ν D.generic J n hn))
      ∀ (P' : TableLevi B E H H' m) (h' : InitialChart.Match D e J' P')
        (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) (τ τ' : B.S.Irr H'),
        Y.IsIrreducible → Y.IsAdmissible → h'.Image Y τ τ' →
        ∀ (π : B.S.Irr H) (a : ℕ),
        let π' := (D.atGroup e hc).dual π
        (HasJordanHolderMultiplicity (TableLevi.induced.{t,v,k,i,g,max (g+1) r,o,u} P' Y τ).obj
            ((B.Y.group H).model π).obj a ↔
          HasJordanHolderMultiplicity (TableLevi.induced.{t,v,k,i,g,max (g+1) r,o,u} P' Y τ').obj
            ((B.Y.group H).model π').obj a) ∧
        (∀ (P : TableLevi B E H H' m) (h : InitialChart.Match D e J P)
          (Z : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)),
          Z.IsIrreducible → Z.IsAdmissible →
          ∀ (φ : GeneralLinear m E →* GeneralLinear m E)
            (ψ : (B.Y.group H').X →* (B.Y.group H').X),
            (∀ x, h'.coords (f x) = (φ (h.coords x).1, ψ (h.coords x).2)) →
            Nonempty (Representation.Equiv (Y.representation.comp φ) Z.representation) →
            let X := ((B.Y.group H').model τ').representation
            Nonempty (Representation.Equiv (X.comp ψ) X) →
            (P'.Multiplicity ((B.Y.group H).model π) Y ((B.Y.group H').model τ) a ↔
              P.Multiplicity ((B.Y.group H).model π') Z ((B.Y.group H').model τ') a))

end Langlands.Endoscopy.CoTempered
