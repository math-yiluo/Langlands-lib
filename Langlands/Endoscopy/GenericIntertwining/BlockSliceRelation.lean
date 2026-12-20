import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSlice
import Langlands.Endoscopy.GenericIntertwining.SimultaneousTests
import Langlands.Representation.RankinSelberg.TwoBlockDeformationAnalysis
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Simultaneous tests for adjacent Jacquet slices -/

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

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B}

local notation "T₀" => F.canonicalTopologicalData

/-- Jacquet evaluation in the normalized block model, as a character functional. -/
def jacquetForm (Ω : Functionals.{u,v} (B := B) ψ π) (s : Fin B.length → ℂ) :
    functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      (induced T₀ B π s).representation :=
  functionalsComap (source F B π s).toIntertwiningMap (Ω s)

theorem entrywise_open (ψ : UnitaryAdditiveCharacter F.Carrier) (n : ℕ) :
    IsOpen ((entrywiseCharacter ψ.complex n).ker : Set (upperUnipotent n F.Carrier)) := by
  cases n with
  | zero => simp [entrywiseCharacter]
  | succ n =>
    rw [entrywiseCharacter_eq_standardCharacter]
    exact isOpen_ker_of_continuous_complex_character _ (standardCharacterContinuous ψ n).continuous

private theorem eval_add {s : Fin B.length → ℂ} (a b : induced T₀ B π s)
    (g : GeneralLinear N F.Carrier) : inducedEval (a + b) g = inducedEval a g + inducedEval b g := rfl

private theorem eval_smul {s : Fin B.length → ℂ} (a : induced T₀ B π s)
    (c : ℂ) (g : GeneralLinear N F.Carrier) : inducedEval (c • a) g = c • inducedEval a g := rfl

private theorem eval_translate {s : Fin B.length → ℂ} (a : induced T₀ B π s)
    (g h : GeneralLinear N F.Carrier) :
    inducedEval ((induced T₀ B π s).representation g a) h = inducedEval a (h * g) := rfl

private theorem eval_ext {s : Fin B.length → ℂ} {a b : induced T₀ B π s}
    (he : ∀ g, inducedEval a g = inducedEval b g) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact funext he

variable {i j : Fin B.length} (hij : i.val + 1 = j.val)
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "τ" => TwoBlock.swap
local notation "t" => (Equiv.swap i j)
local notation "B'" => (permutedShape B (t))
local notation "Q'" => (permutedShape (Q) τ)
local notation "π'" => (permutedBlocks (T := T₀) (B := B) (t) π)
local notation "ρ'" => (permutedBlocks (T := T₀) (B := Q) τ (ρ))
variable (s : Fin B.length → ℂ)
local notation "z" => adjacentPairParameter B hij s
local notation "s'" => (permutedParameter (B := B) (t) s)
local notation "z'" => (permutedParameter (B := Q) τ (z))

local notation "V₀" => induced T₀ B π s
local notation "V₁" => induced T₀ (B') (π') (s')
local notation "W₁" => induced T₀ (Q') (ρ') (z')
local notation "G" => GeneralLinear N F.Carrier

variable (α : AdjacentOutsideDual B hij π s)

theorem TargetSlices.add {a b : V₁} {r q : G → W₁}
    (ha : TargetSlices.{u,v} (π := π) hij s α a r)
    (hb : TargetSlices.{u,v} (π := π) hij s α b q) :
    TargetSlices.{u,v} (π := π) hij s α (a + b) (fun g => r g + q g) := by
  intro g h
  rw [eval_add, eval_add, map_add, map_add, map_add, smul_add, ha g h, hb g h]

theorem TargetSlices.translate {a : V₁} {r : G → W₁}
    (ha : TargetSlices.{u,v} (π := π) hij s α a r) (k : G) :
    TargetSlices.{u,v} (π := π) hij s α ((V₁).representation k a) (fun g => r (g * k)) := by
  intro g h
  rw [eval_translate, mul_assoc]
  exact ha (g * k) h

private theorem slice_add (g : G) (a b : V₀) :
    adjacentPairSlice B hij π s α g (a + b) =
      adjacentPairSlice B hij π s α g a + adjacentPairSlice B hij π s α g b := by
  apply eval_ext.{u,v} (B := Q) (π := ρ) (s := z)
  intro h
  rw [eval_add, adjacentPairSlice_eval, adjacentPairSlice_eval, adjacentPairSlice_eval,
    eval_add, map_add, smul_add]

private theorem slice_smul (g : G) (c : ℂ) (a : V₀) :
    adjacentPairSlice B hij π s α g (c • a) = c • adjacentPairSlice B hij π s α g a := by
  apply eval_ext.{u,v} (B := Q) (π := ρ) (s := z)
  intro h
  rw [eval_smul, adjacentPairSlice_eval, adjacentPairSlice_eval, eval_smul, map_smul, smul_comm]

private theorem slice_translate (g k : G) (a : V₀) :
    adjacentPairSlice B hij π s α g ((V₀).representation k a) =
      adjacentPairSlice B hij π s α (g * k) a := by
  apply eval_ext.{u,v} (B := Q) (π := ρ) (s := z)
  intro h
  rw [adjacentPairSlice_eval, adjacentPairSlice_eval, eval_translate, mul_assoc]

/-- Two ambient sections admit matching pair Jacquet evaluations at every
ambient point, using actual two-block sections in the exchanged order. -/
def SliceMatch (Γ : Functionals.{u,v} (B := Q) ψ (ρ))
    (Γ' : Functionals.{u,v} (B := Q') ψ (ρ')) (f : V₀) (f' : V₁) : Prop :=
  ∃ r : G → W₁, TargetSlices.{u,v} (π := π) hij s α f' r ∧
    ∀ g, jacquetEval.{u,v} (B := Q') (π := ρ') Γ' z' (r g) =
      jacquetEval.{u,v} (B := Q) (π := ρ) Γ z (adjacentPairSlice B hij π s α g f)

/-- The comparison for matching pair evaluations follows from its restriction
to any two spaces of sections testing the ambient character functionals. -/
theorem SliceMatch.compare
    (Γ : Functionals.{u,v} (B := Q) ψ (ρ)) (Γ' : Functionals.{u,v} (B := Q') ψ (ρ'))
    (Ω : Functionals.{u,v} (B := B) ψ π) (Ω' : Functionals.{u,v} (B := B') ψ (π'))
    {A : Submodule ℂ (V₀)} {A' : Submodule ℂ (V₁)}
    (hA : TestsCharacter (V₀).representation (upperUnipotent N F.Carrier)
      (entrywiseCharacter ψ.complex N) A)
    (hA' : TestsCharacter (V₁).representation (upperUnipotent N F.Carrier)
      (entrywiseCharacter ψ.complex N) A')
    (htest : ∀ ⦃f f'⦄, f ∈ A → f' ∈ A' → SliceMatch.{u,v} (π := π) hij s α Γ Γ' f f' →
      jacquetEval.{u,v} (B := B') (π := π') Ω' s' f' = jacquetEval.{u,v} (π := π) Ω s f)
    {f : V₀} {f' : V₁} (h : SliceMatch.{u,v} (π := π) hij s α Γ Γ' f f') :
    jacquetEval.{u,v} (B := B') (π := π') Ω' s' f' = jacquetEval.{u,v} (π := π) Ω s f := by
  obtain ⟨S, hS, hm, hu⟩ := RankinSelberg.TwoBlockDeformation.exists_upperUnipotent_exhaustion F N
  refine hA.compare hA' (V₀).isSmooth (V₁).isSmooth (entrywise_open ψ N) S hS hm hu
    (jacquetForm.{u,v} (π := π) Ω s) (jacquetForm.{u,v} (B := B') (π := π') Ω' s')
    (SliceMatch.{u,v} (π := π) hij s α Γ Γ') ?_ ?_ ?_ htest h
  · rintro a b a' b' ⟨r, hr, er⟩ ⟨q, hq, eq⟩
    refine ⟨fun g => r g + q g, TargetSlices.add hij s α hr hq, fun g => ?_⟩
    rw [slice_add, map_add, map_add, er, eq]
  · rintro c a b ⟨r, hr, er⟩
    refine ⟨fun g => c • r g, TargetSlices.smul hij s hr c, fun g => ?_⟩
    rw [slice_smul, map_smul, map_smul, er]
  · rintro k a b ⟨r, hr, er⟩
    refine ⟨fun g => r (g * k.val), TargetSlices.translate hij s α hr k.val, fun g => ?_⟩
    rw [slice_translate, er]

end Langlands.Endoscopy.GenericIntertwining.BlockLine
