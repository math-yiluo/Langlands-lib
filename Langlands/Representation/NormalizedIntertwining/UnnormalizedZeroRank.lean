import Langlands.Representation.NormalizedIntertwining.Basic

/-!
# The unnormalized intertwining operator in rank zero

The ambient group is trivial and the inversion-coordinate measure has mass one. The
intertwiner sends a constant section to the section with its tensor factors reindexed.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear
open Plancherel Plancherel.StandardIntertwining Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance zeroFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance zeroFieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
local instance zeroFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance zeroGLTopologicalGroup : IsTopologicalGroup (GeneralLinear 0 F.Carrier) :=
  (T).generalLinearTopologicalGroup 0
local instance zeroGLLocallyCompact : LocallyCompactSpace (GeneralLinear 0 F.Carrier) :=
  (T).generalLinearLocallyCompactSpace 0
local instance zeroGLNonarchimedean : NonarchimedeanGroup (GeneralLinear 0 F.Carrier) :=
  (T).generalLinearNonarchimedean 0

variable (B : BlockShape 0) (σ : Equiv.Perm (Fin B.length))
  (π : Blocks.{uF, uV} F.canonicalTopologicalData B)

local instance glSubsingleton : Subsingleton (GeneralLinear 0 F.Carrier) := by
  constructor
  intro a b
  exact Units.ext (Subsingleton.elim _ _)

set_option maxHeartbeats 1000000 in
/-- In rank zero, any section is determined by its value at the identity. -/
def zeroRankIntertwiner (s : Fin B.length → ℂ) :
    InducedMap F.canonicalTopologicalData B (B' := permutedShape B σ) π s (permutedBlocks σ π)
      (permutedParameter σ s) := by
  let B' := permutedShape B σ
  let π' := permutedBlocks σ π
  let t := permutedParameter σ s
  let ρ := twist ((T).parabolicHalfModulus B')
    ((B'.blockTensor (fun i => (twistedBlocks T B' π' t i).representation)).comp
      (B'.leviProjection F.Carrier))
  let constSection := fun v : BlockTensor T B' π' =>
    Induction.smoothFunctionOf (B'.parabolic F.Carrier) ρ (fun _ => v)
      (fun p _ => by rw [Subsingleton.elim p 1, map_one]; rfl) ⊤ (fun _ _ => rfl)
  let reindex := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  refine {
    toLinearMap := {
      toFun f := constSection (reindex (inducedEval («T» := T) (B := B) (π := π) (s := s) f 1))
      map_add' f g := ?_
      map_smul' c f := ?_ }
    isIntertwining' g := ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    funext g₀
    exact map_add reindex (inducedEval («T» := T) (B := B) (π := π) (s := s) f 1)
      (inducedEval («T» := T) (B := B) (π := π) (s := s) g 1)
  · apply Subtype.ext
    apply Subtype.ext
    funext g₀
    exact map_smul reindex c (inducedEval («T» := T) (B := B) (π := π) (s := s) f 1)
  · rw [Subsingleton.elim g 1, map_one, map_one]
    rfl

set_option maxHeartbeats 1000000 in
theorem zeroRankIntertwiner_eval (s : Fin B.length → ℂ) (f : induced T B π s)
    (g : GeneralLinear 0 F.Carrier) :
    inducedEval («T» := T) (B := permutedShape B σ) (π := permutedBlocks σ π)
        (s := permutedParameter σ s) (zeroRankIntertwiner F B σ π s f) g =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
        (inducedEval («T» := T) (B := B) (π := π) (s := s) f 1) :=
  rfl

local instance inversionCoordinatesIsEmpty : IsEmpty (InversionCoordinates B σ) :=
  ⟨fun i => by
    have h : B.length = 0 := Nat.eq_zero_of_le_zero B.length_le
    have hi : (i.1.1.1.1 : ℕ) < B.length := i.1.1.1.1.isLt
    omega⟩

local instance zeroQuotientMeasurable :
    MeasurableSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) :=
  borel _

/-- The empty product of coordinate measures has mass one, as does its quotient image. -/
theorem inversionMeasure_univ_zeroRank [MeasurableSpace F.Carrier]
    (μF : MeasureTheory.Measure F.Carrier) :
    inversionMeasure T B μF σ Set.univ = 1 := by
  change (Measure.map (inversionQuotientPoint B σ)
    (Measure.pi (fun _ : InversionCoordinates B σ => μF))) Set.univ = 1
  rw [Measure.map_apply (measurable_of_subsingleton_codomain _) MeasurableSet.univ,
    Set.preimage_univ]
  exact (@Measure.pi_univ _ _ _ _ (fun _ : InversionCoordinates B σ => μF)
    (fun i => isEmptyElim i)).trans (by simp)

set_option maxHeartbeats 1000000 in
theorem zeroRankIntertwiner_isIntegral [MeasurableSpace F.Carrier]
    (μF : MeasureTheory.Measure F.Carrier) (s : Fin B.length → ℂ) :
    IsIntertwiningIntegral («T» := T) (B := B) μF σ π s (zeroRankIntertwiner F B σ π s) := by
  intro f g
  have hmass := inversionMeasure_univ_zeroRank F B σ μF
  have : IsFiniteMeasure (inversionMeasure T B μF σ) := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hintegrand : integrand B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
      (targetRadical F B σ) (embeddedInducing T B π s) g (toLeviTwisted f) =
        fun _ => inducedEval («T» := T) (B := B) (π := π) (s := s) f 1 := by
    funext q
    induction q using Quotient.inductionOn with
    | h u' =>
      exact congrArg (inducedEval («T» := T) (B := B) (π := π) (s := s) f)
        (Subsingleton.elim ((u' : GeneralLinear 0 F.Carrier) * g) 1)
  let reindex := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  change HarmonicAnalysis.SmoothWeakIntegral.HasIntegral _ (inversionMeasure T B μF σ) _
    (reindex.symm (inducedEval («T» := T) (B := permutedShape B σ) (π := permutedBlocks σ π)
      (s := permutedParameter σ s) (zeroRankIntertwiner F B σ π s f) (weylRepresentative B σ * g)))
  rw [hintegrand, zeroRankIntertwiner_eval, reindex.symm_apply_apply]
  intro ℓ
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, measureReal_def, hmass, ENNReal.toReal_one, one_smul]

set_option maxHeartbeats 1000000 in
/-- The constant chart numerator and denominator one present the rank-zero family. -/
theorem exists_unnormalizedPresentation_zero [MeasurableSpace F.Carrier]
    (μF : MeasureTheory.Measure F.Carrier) :
    ∃ P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation («T» := T) (B := B) μF σ π P := by
  let reindex := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let Q : CompactChart T B π →ₗ[ℂ] CompactChart T (permutedShape B σ) (permutedBlocks σ π) :=
    LinearMap.pi fun _ => reindex.toLinearMap.comp (LinearMap.proj 1)
  let P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ) :=
    { den := 1
      den_ne_zero := ⟨0, one_ne_zero⟩
      chartNumerator := fun _ => Q
      chartNumerator_polynomial := fun v => isPolynomialOn_const (Q v)
      num := zeroRankIntertwiner F B σ π
      chart := fun s f => funext (fun k => zeroRankIntertwiner_eval F B σ π s f k) }
  refine ⟨P, 0, fun s _ => ⟨one_ne_zero, ?_⟩⟩
  change IsIntertwiningIntegral («T» := T) (B := B) μF σ π s
    ((1 : ℂ)⁻¹ • zeroRankIntertwiner F B σ π s)
  simpa only [inv_one, one_smul] using zeroRankIntertwiner_isIntegral F B σ π μF s

end Langlands.NormalizedIntertwining.Unnormalized
