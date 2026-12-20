import Langlands.Endoscopy.GenericIntertwining.BlockReduction
import Langlands.Endoscopy.GenericIntertwining.BlockTestProduct
import Langlands.Endoscopy.GenericIntertwining.PinnedPairTransportProof

/-! # Compact tests on the parameter line for block operators -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Endoscopy.GenericIntertwining

open Filter GeneralLinear NormalizedIntertwining HarmonicAnalysis Classification BlockModels
open scoped _root_.Topology

universe u v z

section Products

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G}
    {w : Lift D E} {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}

/-- Pass from a product indexed by a finite set to any enumeration of it. -/
def Lift.LineEvaluations.of_products (x : w.LineEvaluations π J R)
    {ι : Type z} [DecidableEq ι] {l : List ι} {I : Finset ι} (hl : l.Nodup) (hi : l.toFinset = I)
    (C : ι → ℂ → ℂ) {s : ℂ} (hs : s ∈ x.S)
    (ht : ∀ᶠ t in 𝓝[≠] s, Lift.Segment.Coefficient (w := w)
      ⟨π t, J t, x.Ω t, x.Ωw t⟩ (∏ a ∈ I, C a t)) :
    w.Evaluations π J R (fun t => (l.map (fun a => C a t)).prod) := by
  refine ⟨x.U, x.χ, x.K, x.cell, x.ω, x.Ω, x.Ωw, x.S, x.A, s, x.source, hs,
    ?_, x.mero, x.regular⟩
  filter_upwards [ht] with t h
  rw [← List.prod_toFinset _ hl, hi]
  exact h

end Products

namespace BlockLine.Operators

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} {B : BlockShape N}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearSecondCountableTopology n

variable [MeasurableSpace (GeneralLinear N F.Carrier)]
  {X : Operators.{u,v} ν w π} {d : Fin B.length → ℂ} {l : List (Fin B.length × Fin B.length)}

/-- The unnormalized operator on the original block tensor, with the two
Whittaker functionals from the line. -/
def segment (X : Operators.{u,v} ν w π) (x : X.Line d) (t : ℂ) :
    (weyl F B w).Segment x.χ (BlockTensor F.canonicalTopologicalData B π) :=
  ⟨leviAction F B π (parameter d t), atParameter X.J (parameter d t), x.Ω t, x.Ωw t⟩

/-- At a parameter on the line, use the signed GL lifts and self-dual
measure, and test the maximal coefficients of the given presentation. -/
def Tests (X : Operators.{u,v} ν w π) (x : X.Line d) (t : ℂ) : Prop :=
  TestProduct F x.χ _ ν.val.measure B w (X.segment x t)
    (fun a => coefficient F d X.L X.D X.e a t)

variable [BorelSpace (GeneralLinear N F.Carrier)]

/-- The product identity on a punctured neighborhood supplies the missing
coefficient field for every enumeration of the inversions. -/
def evaluations_of_tests (x : X.Line d) {s : ℂ} (hs : s ∈ x.S)
    (ht : ∀ᶠ t in 𝓝[≠] s, X.Tests x t) (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) : X.Evaluations d l := by
  let := ν.val.isAddHaar
  let := ν.val.regular
  exact x.of_products hl hi (coefficient F d X.L X.D X.e) hs
    (ht.mono fun _ h => TestProduct.coefficient (F := F) (μ := ν.val.measure) h)

/-- Ordinary matching with independent compact tests on the punctured set. -/
theorem stable_of_tests (x : X.Line d) {s : ℂ} (hs : s ∈ x.S)
    (ht : ∀ᶠ t in 𝓝[≠] s, X.Tests x t) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (π (w i))) :
    (weyl F B w).WhittakerEquation (leviAction F B π (parameter d 0))
      (atParameter X.R (parameter d 0)) (x.Ω 0) (x.Ωw 0) := by
  let I := permutationInversions B.length w
  exact stable (X := X) (evaluations_of_tests x hs ht I.nodup_toList I.toList_toFinset)
    I.nodup_toList I.toList_toFinset hd hπ hw

/-- Pinned matching with the same tests, using pair transport in the limit. -/
theorem twisted_of_tests {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) (x : X.Line d) {s : ℂ} (hs : s ∈ x.S)
    (ht : ∀ᶠ t in 𝓝[≠] s, X.Tests x t) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev))) :
    (weyl F B w).WhittakerEquation (leviAction F B π (parameter d 0))
      (atParameter X.R (parameter d 0)) (x.Ω 0) (x.Ωw 0) := by
  let I := permutationInversions B.length w
  exact twisted (X := X) pinnedPairTransport c hc hcont
    (evaluations_of_tests x hs ht I.nodup_toList I.toList_toFinset)
    I.nodup_toList I.toList_toFinset hd hπ hw

end BlockLine.Operators
end Langlands.Endoscopy.GenericIntertwining
