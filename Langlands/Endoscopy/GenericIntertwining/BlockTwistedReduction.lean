import Langlands.Endoscopy.GenericIntertwining.BlockCoefficientStatement
import Langlands.Endoscopy.GenericIntertwining.BlockTwistedStatement

/-! # From the chamber coefficient to individual normalized maps -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining Classification HarmonicAnalysis Whittaker MeasureTheory

universe u v z

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

section

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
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
local notation "U₀" => upperUnipotent N F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex N
local notation "E" => permutedShape B w
local notation "π'" => permutedBlocks w π

/-- Comparison for an individual map at zero, independent of the presentation
of that map by a rational family. -/
def PreservesAtZero (Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s)))
    (Ω' : ∀ s, functionals U₀ χ₀ ((standard F E).ind (leviAction F E π' s)))
    (R : InducedMap T₀ B π 0 π' (permutedParameter w 0)) : Prop :=
  ∀ f : induced T₀ B π 0,
    (Ω' 0).val (source F E π' 0 (R f)) = (Ω 0).val (source F B π 0 f)

theorem PreservesAtZero.of_valueEquation
    {Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals U₀ χ₀ ((standard F E).ind (leviAction F E π' s))}
    {X : BlockLine.Operators.{u,v} ν w π} (h : X.ValueEquation Ω Ω' 1) :
    PreservesAtZero.{u,v} (F := F) (B := B) (w := w) (π := π) (ψ := ψ) Ω Ω' (X.R.value 0) := by
  intro f
  exact (one_mul _).symm.trans (h f)

theorem PreservesAtZero.of_normalized
    {Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals U₀ χ₀ ((standard F E).ind (leviAction F E π' s))}
    {R : InducedMap T₀ B π 0 π' (permutedParameter w 0)}
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hR : IsNormalizedValue.{u,v} F ψ ν w π 0 R)
    (h : ∀ X : BlockLine.Operators.{u,v} ν w π, X.ValueEquation Ω Ω' 1) :
    PreservesAtZero.{u,v} (F := F) (B := B) (w := w) (π := π) (ψ := ψ) Ω Ω' R := by
  obtain ⟨X, he⟩ := BlockLine.Operators.of_value.{u,v} (F := F) (B := B) (π := π)
    (ν := ν) (w := w) (A := R) hπ hR
  exact Eq.mp (congrArg
    (PreservesAtZero.{u,v} (F := F) (B := B) (w := w) (π := π) (ψ := ψ) Ω Ω') he)
    (PreservesAtZero.of_valueEquation.{u,v} (F := F) (B := B) (w := w) (π := π)
      (ψ := ψ) (ν := ν) (X := X) (Ω := Ω) (Ω' := Ω') (h X))

/-- Ordinary matching of the blocks also suffices for each normalized value. -/
theorem ChamberCoefficient.stable (h : ChamberCoefficient.{u,v})
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (π (w i)))
    {ω : functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation} (hω : ω.val ≠ 0)
    {Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals U₀ χ₀ ((standard F E).ind (leviAction F E π' s))}
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω.val Ω)
    (hΩ' : JacquetFamily F E π' ψ ν.val.measure
      (ω.val.comp (tensorReindex π w).symm.toLinearMap) Ω')
    {R : InducedMap T₀ B π 0 π' (permutedParameter w 0)}
    (hR : IsNormalizedValue.{u,v} F ψ ν w π 0 R) :
    PreservesAtZero.{u,v} (F := F) (B := B) (w := w) (π := π) (ψ := ψ) Ω Ω' R := by
  refine PreservesAtZero.of_normalized.{u,v} (π := π) (w := w) (ν := ν) (R := R)
    (Ω := Ω) (Ω' := Ω') hπ hR fun X => ?_
  exact BlockLine.Operators.ChamberEquation.stable (X := X) (Ω := Ω) (Ω' := Ω')
    (ω := ω.val) (ω' := ω.val.comp (tensorReindex π w).symm.toLinearMap)
    (h F B ψ ν π w hπ ω hω Ω Ω' hΩ hΩ' X) hΩ hΩ' hπ hw

end

/-- For reversed pinned matching this gives the twisted GL equation. -/
theorem ChamberCoefficient.twisted (h : ChamberCoefficient.{u,v}) : TwistedWhittaker.{u,v,z} := by
  intro p hp F K hK alg c hc hcont N B T mG hG
  have hm := hG.measurable_eq
  subst mG
  intro ψ ν π w hπ hw ω hω
  dsimp only
  intro Ω Ω' hΩ hΩ' R hR
  refine PreservesAtZero.of_normalized.{u,v} (π := π) (w := w) (ν := ν) (R := R)
    (Ω := Ω) (Ω' := Ω') hπ hR fun X => ?_
  exact BlockLine.Operators.ChamberEquation.twisted (X := X) (Ω := Ω) (Ω' := Ω')
    (ω := ω.val) (ω' := ω.val.comp (tensorReindex π w).symm.toLinearMap)
    (h F B ψ ν π w hπ ω hω Ω Ω' hΩ hΩ' X) c hc hcont hΩ hΩ' hπ hw

end Langlands.Endoscopy.GenericIntertwining.BlockModels
