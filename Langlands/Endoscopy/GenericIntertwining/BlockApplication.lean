import Langlands.Endoscopy.GenericIntertwining.BlockFamily
import Langlands.Endoscopy.GenericIntertwining.TwoBlockApplication
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof

/-! # Whittaker comparison from the inversion coefficients for GL blocks -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open Filter GeneralLinear NormalizedIntertwining HarmonicAnalysis _root_.Polynomial
open Classification BlockModels
open scoped _root_.Topology

universe u v z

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

/-- Rational operator families with both polynomial factors needed for
the coefficient calculation. -/
structure Operators (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (w : Equiv.Perm (Fin B.length)) (π : Blocks.{u,max u v} F.canonicalTopologicalData B) where
  L : Fin B.length → Fin B.length → ℂ[X]
  D : Fin B.length → Fin B.length → ℂ[X]
  e : Fin B.length → Fin B.length → ℂˣ × ℤ
  J : Family w π
  R : Family w π
  presentation : Presentation.{u,v} ψ ν w π L e J R
  dual : ∀ a ∈ permutationInversions B.length w, IsBlockPairLPolynomial.{u,v} F ψ ν
    (contragredientBlock π a.1) (π a.2) (D a.1 a.2)

namespace Operators

/-- Any normalized value at zero can be presented with these data. -/
theorem of_value (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    {A : InducedMap F.canonicalTopologicalData B π 0 (permutedBlocks w π) (permutedParameter w 0)}
    (hA : IsNormalizedValue.{u,v} F ψ ν w π 0 A) :
    ∃ X : Operators.{u,v} ν w π, X.R.value 0 = A := by
  obtain ⟨P, hP⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  obtain ⟨R, ⟨L, e, J, hf, hi, hc⟩, hr, rfl⟩ := hA
  exact ⟨⟨L, fun i j => P j i, e, J, R, ⟨hf, hi, hc, hr⟩,
    fun a _ => PairTable.swap (hP.pair a.2 a.1)⟩, rfl⟩

/-- Holomorphy in the closed tempered chamber gives such families at zero,
with nonzero normalized value. -/
theorem exists_of_tempered (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (w : Equiv.Perm (Fin B.length))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) :
    ∃ X : Operators.{u,v} ν w π, X.R.value 0 ≠ 0 := by
  obtain ⟨⟨R, hR, hr⟩, hn⟩ := temperedHolomorphy.{u,v} p F ψ ν N B π
    (fun i => ⟨(hπ i).1, (hπ i).2.isAdmissible, (hπ i).2⟩) w 0 (by simp)
  have hv := TwoBlock.normalized_value hR hr
  obtain ⟨X, he⟩ := of_value hπ hv
  exact ⟨X, he.symm ▸ hn _ hv⟩

variable [MeasurableSpace (GeneralLinear N F.Carrier)]
    {d : Fin B.length → ℂ} {l : List (Fin B.length × Fin B.length)}

/-- Inputs for the Jacquet comparison, with the product of the local
coefficient expressions in the order of the steps. -/
abbrev Evaluations (X : Operators.{u,v} ν w π) (d : Fin B.length → ℂ)
    (l : List (Fin B.length × Fin B.length)) :=
  (weyl F B w).Evaluations (fun t => leviAction F B π (parameter d t))
    (fun t => atParameter X.J (parameter d t)) (fun t => atParameter X.R (parameter d t))
    (fun t => (l.map (fun a => coefficient F d X.L X.D X.e a t)).prod)

variable {X : Operators.{u,v} ν w π}

/-- The maximal coefficients yield the comparison with the remaining
inversion scalar, even in the absence of a stabilizer. -/
theorem scaled (x : X.Evaluations d l) (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) :
    x.Scaled (∏ a ∈ permutationInversions B.length w, blockRatio F X.L X.D a) := by
  have ht := product_limit hl hi hd.distinct hπ X.presentation.factors X.dual
  refine (x.comparison (r := normalizer F w d X.L X.e) ?_ ?_).scaled x.source ht
  · simp only [← List.prod_toFinset _ hl]
    exact MeromorphicOn.fun_prod fun a _ => coefficient_meromorphic F d X.L X.D X.e a _
  · filter_upwards [X.presentation.normalization hd hπ] with t ht'
    exact atParameter_smul ht'

/-- The Whittaker equation under ordinary block matching. -/
theorem stable (x : X.Evaluations d l) (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (π (w i))) : x.Equation := by
  have h := scaled x hl hi hd hπ
  rw [PairTable.stable hπ hw X.presentation.factors X.dual] at h
  exact x.equation_of_scaled h

/-- The Whittaker equation under pinned matching. The ordered pair transport
is stated separately and used only in the cancellation of the limit. -/
theorem twisted (hθ : PinnedPairTransport.{u,v,z}) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) (x : X.Evaluations d l) (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) (hd : Positive w d)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev))) : x.Equation := by
  have h := scaled x hl hi hd hπ
  rw [PairTable.twisted hθ c hc hcont hπ hw X.presentation.factors X.dual] at h
  exact x.equation_of_scaled h

end Operators

end Langlands.Endoscopy.GenericIntertwining.BlockLine
