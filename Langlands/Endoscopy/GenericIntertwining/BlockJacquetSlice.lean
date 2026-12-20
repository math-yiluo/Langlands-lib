import Langlands.Endoscopy.GenericIntertwining.BlockPairChamber

/-! # Jacquet functionals on the merged GL factor -/

noncomputable section

set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis _root_.Polynomial
open ProductLeviChamber BlockModels Whittaker MeasureTheory

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local notation "T₀" => F.canonicalTopologicalData
variable {i j : Fin B.length} (hij : i.val + 1 = j.val)
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "τ" => TwoBlock.swap
local notation "t" => (Equiv.swap i j)
local notation "B'" => (permutedShape B (t))
local notation "Q'" => (permutedShape (Q) τ)
local notation "π'" => (permutedBlocks (T := T₀) (B := B) (t) π)
local notation "ρ'" => (permutedBlocks (T := T₀) (B := Q) τ (ρ))

/-- The scalar obtained by applying a Jacquet functional to a section
in the normalized intertwining model. -/
def jacquetEval (Ω : Functionals.{u,v} ψ π) (s : Fin B.length → ℂ) :
    induced T₀ B π s →ₗ[ℂ] ℂ :=
  (Ω s).val.comp (source F B π s).toLinearMap

section Slice
variable (s : Fin B.length → ℂ)
local notation "z" => adjacentPairParameter B hij s
local notation "s'" => (permutedParameter (B := B) (t) s)
local notation "z'" => (permutedParameter (B := Q) τ (z))

/-- A system of sections in the exchanged pair, tested on every matrix.
Undo both tensor reindexings before contraction. -/
def TargetSlices (α : AdjacentOutsideDual B hij π s)
    (f' : induced T₀ (B') (π') (s'))
    (r : GeneralLinear N F.Carrier → induced T₀ (Q') (ρ') (z')) : Prop :=
  ∀ (g : GeneralLinear N F.Carrier) (h : GeneralLinear (B.size i + B.size j) F.Carrier),
    (adjacentPairHalfModulus (T := T₀) B hij h : ℂ)⁻¹ • adjacentPairSliceValue B hij π s α
      ((tensorReindex (T := T₀) (B := B) π (t)).symm
        (inducedEval (T := T₀) (B := B') (π := π') (s := s') f'
          (adjacentPairEmbedding B hij h * g))) =
    (tensorReindex (T := T₀) (B := Q) (ρ) τ).symm
      (inducedEval (T := T₀) (B := Q') (π := ρ') (s := z') (r g) h)

private theorem inducedEval_smul (c : ℂ) (f : induced T₀ B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval (T := T₀) (B := B) (π := π) (s := s) (c • f) g =
      c • inducedEval (T := T₀) (B := B) (π := π) (s := s) f g := rfl

theorem TargetSlices.smul {α : AdjacentOutsideDual B hij π s}
    {f' : induced T₀ (B') (π') (s')} {r : GeneralLinear N F.Carrier → induced T₀ (Q') (ρ') (z')}
    (hr : TargetSlices.{u,v} (π := π) hij s α f' r) (c : ℂ) :
    TargetSlices.{u,v} (π := π) hij s α (c • f') (fun g => c • r g) := by
  intro g h
  rw [inducedEval_smul, inducedEval_smul, map_smul, map_smul, map_smul, smul_comm, hr g h]

/-- The pair operator applied to each source slice is a system of
target slices of the ambient operator. -/
theorem targetSlices_of_integrals
    {J : InducedMap T₀ B π s (π') (s')} {J₂ : InducedMap T₀ (Q) (ρ) (z) (ρ') (z')}
    (hJ : IsIntertwiningIntegral ν.val.measure (t) π s J)
    (hJ₂ : IsIntertwiningIntegral (T := T₀) (B := Q) ν.val.measure τ (ρ) (z) J₂)
    (α : AdjacentOutsideDual B hij π s) (f : induced T₀ B π s) :
    TargetSlices.{u,v} (π := π) hij s α (J f)
      (fun g => J₂ (adjacentPairSlice B hij π s α g f)) := by
  exact fun g h => adjacentPairSliceValue_integral (T := T₀) B hij π s ν.val
    (by infer_instance) hJ hJ₂ α f g h

end Slice

/-- Equality of the scalar functions on the ambient group obtained by
applying the pair Jacquet functionals implies equality of the two full
Jacquet evaluations. This involves arbitrary sections and no intertwiner. -/
def SliceDescent (Ω : Functionals.{u,v} ψ π) (Ω' : Functionals.{u,v} (B := B') ψ (π'))
    (Γ : Functionals.{u,v} (B := Q) ψ (ρ)) (Γ' : Functionals.{u,v} (B := Q') ψ (ρ')) : Prop :=
  ∀ s : Fin B.length → ℂ,
  let z := adjacentPairParameter B hij s
  let s' := permutedParameter (B := B) (t) s
  let z' := permutedParameter (B := Q) τ z
  ∃ α : AdjacentOutsideDual B hij π s,
  ∀ (f : induced T₀ B π s) (f' : induced T₀ (B') (π') s')
    (r : GeneralLinear N F.Carrier → induced T₀ (Q') (ρ') z'),
    TargetSlices.{u,v} (π := π) hij s α f' r →
    (∀ g, jacquetEval.{u,v} (B := Q') (π := ρ') Γ' z' (r g) =
      jacquetEval.{u,v} (B := Q) (π := ρ) Γ z (adjacentPairSlice B hij π s α g f)) →
    jacquetEval.{u,v} (B := B') (π := π') Ω' s' f' = jacquetEval.{u,v} (π := π) Ω s f

/-- Transfer a realized coefficient on the pair. Put the scalar into the
exchanged sections, so only equality of functions is used in descent. -/
theorem SliceDescent.integralComparison
    {Ω : Functionals.{u,v} ψ π} {Ω' : Functionals.{u,v} (B := B') ψ (π')}
    {Γ : Functionals.{u,v} (B := Q) ψ (ρ)} {Γ' : Functionals.{u,v} (B := Q') ψ (ρ')}
    (h : SliceDescent.{u,v} (π := π) hij Ω Ω' Γ Γ')
    {L D : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hc : Realized.{u,v} (B := Q) ν τ (ρ) Γ Γ' (fun z => ∏ a ∈ permutationInversions 2 τ,
      pairGamma F (fun _ _ => L i j) (fun _ _ => D i j) (fun _ _ => e i j) z a)) :
    IntegralComparison.{u,v} ν (t) π L D e Ω Ω' := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, fun s hs J hJ f => ?_⟩
  let z := adjacentPairParameter B hij s
  let s' := permutedParameter (B := B) (t) s
  let z' := permutedParameter (B := Q) τ z
  obtain ⟨J₂, hJ₂, he⟩ := hc z (Chamber.pair hij hs)
  obtain ⟨α, hα⟩ := h s
  let C := ∏ a ∈ permutationInversions B.length (t), pairGamma F L D e s a
  have hr := targetSlices_of_integrals.{u,v} (ν := ν) (π := π) hij s hJ hJ₂ α f
  have hscl := TargetSlices.smul.{u,v} (π := π) hij s hr C
  change C * jacquetEval.{u,v} (B := B') (π := π') Ω' s' (J f) =
    jacquetEval.{u,v} (π := π) Ω s f
  rw [← smul_eq_mul, ← map_smul]
  refine hα f _ _ hscl (fun g => ?_)
  rw [map_smul, smul_eq_mul]
  have hp := he (adjacentPairSlice B hij π s α g f)
  unfold C
  rw [← pairGamma_adjacent (F := F) hij L D e s]
  exact hp

/-- For any compatible full Jacquet families one can take a nonzero
generic form on the pair for which the Jacquet evaluations descend. -/
def HasJacquetSlices (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (π : Blocks.{u,max u v} T₀ B) (hij : i.val + 1 = j.val) : Prop :=
  ∀ (ω : Module.Dual ℂ (BlockTensor T₀ B π)), ω ≠ 0 →
    ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation →
  ∀ (Ω : Functionals.{u,v} ψ π) (Ω' : Functionals.{u,v} (B := B') ψ (permutedBlocks (t) π)),
    JacquetFamily F B π ψ ν.val.measure ω Ω →
    JacquetFamily F (B') (permutedBlocks (t) π) ψ ν.val.measure (permutedDual π (t) ω) Ω' →
  let R := adjacentPairBlocks B hij π
  let R' := permutedBlocks (B := Q) τ R
  ∃ η : Module.Dual ℂ (BlockTensor T₀ (Q) R), η ≠ 0 ∧
    η ∈ functionals (leviUpperUnipotent (Q)) (leviWhittakerCharacter (Q) ψ.complex)
      (leviTensor T₀ (Q) R 0).representation ∧
    ∀ (Γ : Functionals.{u,v} (B := Q) ψ R) (Γ' : Functionals.{u,v} (B := Q') ψ R'),
      JacquetFamily F (Q) R ψ ν.val.measure η Γ →
      JacquetFamily F (Q') R' ψ ν.val.measure (permutedDual (B := Q) R τ η) Γ' →
      SliceDescent.{u,v} (π := π) hij Ω Ω' Γ Γ'

/-- Supply both pair families by Jacquet existence, and apply the signed
two-block equation to their actual intertwining integral. -/
theorem HasJacquetSlices.hasCoefficient (hj : JacquetExistence.{u,max u v})
    (h : TwoBlockCoefficientStatement.{u,v})
    (hπ : ∀ a, (π a).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π a).representation)
    (hs : HasJacquetSlices.{u,v} ν π hij) : HasCoefficient.{u,v} ν (t) π := by
  intro ω hn hω Ω Ω' hΩ hΩ' L D e hf hd
  obtain ⟨η, hηn, hη, hcomp⟩ := hs ω hn hω Ω Ω' hΩ hΩ'
  have ht := pair_tempered (π := π) hij hπ
  obtain ⟨Γ, hΓ⟩ := hj F (Q) (ρ) ψ ν.val.measure η ht hηn hη
  have hn' := permutedDual_ne_zero (B := Q) (ρ) τ η hηn
  have hη' := permutedDual_mem (B := Q) (ρ) τ η ψ.complex hη
  obtain ⟨Γ', hΓ'⟩ := hj F (Q') (ρ') ψ ν.val.measure (permutedDual (B := Q) (ρ) τ η)
    (fun a => ht (τ⁻¹ a)) hn' hη'
  have hc := realized_pair.{u,v} (π := π) (ν := ν) hij h hπ η hηn hη Γ Γ' hΓ hΓ' L D e hf hd
  exact SliceDescent.integralComparison.{u,v} (ν := ν) (π := π) (L := L) (D := D) (e := e)
    (Γ := Γ) (Γ' := Γ') (Ω := Ω) (Ω' := Ω') hij (hcomp Γ Γ' hΓ hΓ') hc

end Langlands.Endoscopy.GenericIntertwining.BlockLine
