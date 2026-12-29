import Langlands.Endoscopy.TwistedAubert.FactorTransport
import Langlands.Endoscopy.TwistedAubert.IntegralLine
import Langlands.Endoscopy.TwistedAubert.ProperPlacements
import Langlands.Endoscopy.TwistedAubert.RowDirection

/-! # From integral comparisons in sorted coordinates to fixed support pieces -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n r : ℕ}
    {ψ : letI := E.canonicalTopologicalData.topology; UnitaryAdditiveCharacter E.Carrier}
    (ν : LocalFactor.PadicAbelian.SelfDualHaar E.canonicalTopologicalData ψ)

namespace CompactVariation
variable {B : BlockShape n} (π : Blocks.{u,max u v} E.canonicalTopologicalData B)
  (σ : Equiv.Perm (Fin B.length)) (d : Fin B.length → ℂ)

/-- The two compact-model endomorphisms commute across the integral at every
point of the line where that integral exists. -/
def IntegralComparison (a : Module.End ℂ (induced E.canonicalTopologicalData B π 0))
    (b : Module.End ℂ (induced E.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) 0)) : Prop :=
  letI := E.canonicalTopologicalData.topology
  letI : MeasurableSpace E.Carrier := borel _
  ∀ (z : ℂ) A, IsIntertwiningIntegral ν.val.measure σ π (z • d) A →
    ∀ x, fixedMap A (a x) = b (fixedMap A x)

variable {ν π σ d}

set_option maxHeartbeats 1400000 in
theorem IntegralComparison.common (hπ : ∀ i, letI := E.canonicalTopologicalData.topology
    Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (hd : Separates σ d)
    {a : Module.End ℂ (induced E.canonicalTopologicalData B π 0)}
    {b : Module.End ℂ (induced E.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) 0)} (h : IntegralComparison ν π σ d a b) :
    letI := E.canonicalTopologicalData.topology
    CommonFactors (Rep.of (induced E.canonicalTopologicalData B π 0).representation) a
      (Rep.of (induced E.canonicalTopologicalData (permutedShape B σ)
        (permutedBlocks σ π) 0).representation) b := by
  let := E.canonicalTopologicalData.topology
  refine normalized_common.{u,v} (F := E) (B := B) (π := π) (σ := σ) (d := d)
    (a := fun _ => a) (b := fun _ => b) ψ ν hπ hd
    (AnalyticOperator.const a) (AnalyticOperator.const b) (Filter.Eventually.of_forall ?_)
  intro z A hA
  exact normalized_of_integral (π := π) (ν := ν) (a := a) (b := b) hd h z hA

end CompactVariation

namespace GLComplex.Columns
open Aubert.ActualCutComplex CompactVariation
local instance topology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance topGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)
    {P : PairSizes n r} {σ : Equiv.Perm (Fin L.shape.length)}
    (pairs : ColumnOrbits L.shape σ P)

set_option maxHeartbeats 1600000 in
/-- It suffices to check the ordinary integral in the direction given by each
reflected row assignment. Only the chart at parameter zero enters this test. -/
def SortedIntegrals : Prop :=
  ∀ (s : Cuts n) (hs : reflect s = s)
    (O : SupportOrder E.canonicalTopologicalData L.shape (Aubert.ActualCutComplex.shape s))
    (H : SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs))
    (i : (paired H.domains).Fixed)
    (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)),
    x.cell.val = O.index i.val → (∀ j, x.val (σ j) = (x.val j).rev) →
    ∃ e : (piece (L.support O) i.val).ρ.Equiv
        (NormalizedIntertwining.induced E.canonicalTopologicalData (permutedShape L.shape x.order)
          (permutedBlocks x.order L.blocks) 0).representation,
      IntegralComparison ν L.blocks x.order x.direction
        (L.zeroChart.toLinearEquiv.conj Y.T.toLinearMap)
        (e.toLinearEquiv.conj ((paired H.domains).fixedAction i))

set_option maxHeartbeats 2300000 in
theorem placementComparisons_of_integrals (h : SortedIntegrals ν L pairs) :
    L.PlacementComparisons pairs := by
  intro m _ a O H i hi
  have hc : (Aubert.ActualCutComplex.shape (P.cuts a)).reverse =
      Aubert.ActualCutComplex.shape (P.cuts a) :=
    RowOrbits.symmetric (by rw [BlockShape.cuts_cutEquiv_symm]; exact P.stable a)
  have he : pairs.partner O.index (P.stable a) i.val = i.val := i.property
  have hw := pairs.partner_coset O.index (P.stable a) i.val
  rw [he] at hw
  obtain ⟨x,hx,hr⟩ := pairs.assignment_of_fixed hc ⟨O.index i.val,hi⟩ hw
  obtain ⟨e,hI⟩ := h _ (P.stable a) O H i x (congrArg Subtype.val hx) hr
  have hπ : ∀ j, Representation.IsIrreducible (L.blocks j).representation ∧
      (L.blocks j).IsAdmissible := fun j => ⟨(L.A j).property.1,(L.A j).property.2.1⟩
  exact CommonFactors.of_conjugate e L.zeroChart (hI.common hπ x.separates).symm

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
