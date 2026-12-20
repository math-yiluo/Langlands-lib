import Langlands.Endoscopy.GenericIntertwining.BlockJacquetFibers
import Langlands.Endoscopy.GenericIntertwining.BlockSliceRelation

/-! # Jacquet integration on a common outer radical -/

noncomputable section

set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance chartFieldMeasure : MeasurableSpace F.Carrier := borel _
local instance chartFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance chartCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance chartGLMeasure (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance chartGLBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {N M : ℕ} {B : BlockShape N} {Q : BlockShape M}
  {ψ : UnitaryAdditiveCharacter F.Carrier}
  {μ : Measure F.Carrier} [μ.IsAddHaarMeasure]
  {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
  {ρ : Blocks.{u,max u v} F.canonicalTopologicalData Q}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {η : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData Q ρ)}
  {Ω : Functionals.{u,v} (B := B) ψ π} {Γ : Functionals.{u,v} (B := Q) ψ ρ}
  {s : Fin B.length → ℂ} {z : Fin Q.length → ℂ}

local notation "C" => jacquetCell F B μ
local notation "D" => jacquetCell F Q μ
local notation "T₀" => F.canonicalTopologicalData

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {ι : GeneralLinear M F.Carrier →* GeneralLinear N F.Carrier}
  {δ : GeneralLinear M F.Carrier →* ℂˣ} {g : Y → GeneralLinear N F.Carrier} {χ : Y → ℂˣ}

/-- A product change of variables between the two Jacquet cells, with
compatible representatives, outer half modulus and inverse characters. -/
def JacquetChart (B : BlockShape N) (Q : BlockShape M)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ν : Measure Y) (ι : GeneralLinear M F.Carrier →* GeneralLinear N F.Carrier)
    (δ : GeneralLinear M F.Carrier →* ℂˣ) (g : Y → GeneralLinear N F.Carrier) (χ : Y → ℂˣ) : Prop :=
  let A := jacquetCell F B μ
  let P := jacquetCell F Q μ
  ∃ e : P.domain × Y → A.domain, JacquetFibers e P.μ ν A.μ ∧
    (∀ x : P.domain, δ (P.long⁻¹ * x.val) = 1) ∧
    ∀ (x : P.domain) (y : Y),
      A.long⁻¹ * (e (x, y)).val = ι (P.long⁻¹ * x.val) * g y ∧
      (entrywiseCharacter ψ.complex N (Subgroup.inclusion A.le (e (x, y))) : ℂ)⁻¹ =
        (entrywiseCharacter ψ.complex M (Subgroup.inclusion P.le x) : ℂ)⁻¹ * (χ y : ℂ)

/-- In a chart one may calculate the ambient value by the outer integral
of the inner Jacquet evaluations. Only scalar restrictions are compared. -/
theorem JacquetChart.eval [SFinite ν] (hc : JacquetChart B Q ψ μ ν ι δ g χ)
    (hΩ : JacquetFamily F B π ψ μ ω Ω) (hΓ : JacquetFamily F Q ρ ψ μ η Γ)
    (f : induced T₀ B π s) (r : Y → induced T₀ Q ρ z)
    (hf : HasCompactSupport (cellRestriction ψ μ ω f))
    (hr : ∀ y h, (δ h : ℂ)⁻¹ * ω (inducedEval f (ι h * g y)) = η (inducedEval (r y) h)) :
    (∫ y, jacquetEval.{u,v} (B := Q) (π := ρ) Γ z (r y) * (χ y : ℂ) ∂ν) =
      jacquetEval.{u,v} (B := B) (π := π) Ω s f := by
  obtain ⟨e, hp, hδ, he⟩ := hc
  refine (jacquetEval_of_fibers.{u,v} (B := B) (Q := Q) (π := π) (ρ := ρ)
    hp hΩ hΓ f r χ hf ?_).2
  intro x y
  have h := hr y ((D).long⁻¹ * x.val)
  rw [hδ, Units.val_one, inv_one, one_mul] at h
  simp only [cellRestriction, JacquetCell.integrand, source_eval]
  rw [(he x y).1, (he x y).2, h, mul_assoc]

/-- Detection of all upper unipotent character forms on a stable space
of sections having compactly supported scalar Jacquet restrictions. -/
def TestsOnCell (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ω : Module.Dual ℂ (BlockTensor T₀ B π)) (s : Fin B.length → ℂ) : Prop :=
  ∃ A : Submodule ℂ (induced T₀ B π s),
    TestsCharacter (induced T₀ B π s).representation (upperUnipotent N F.Carrier)
      (entrywiseCharacter ψ.complex N) A ∧
    ∀ f ∈ A, HasCompactSupport (cellRestriction ψ μ ω f)

variable {i j : Fin B.length} (hij : i.val + 1 = j.val)
local notation "P₂" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "R₂" => adjacentPairBlocks B hij π
local notation "τ" => TwoBlock.swap
local notation "t" => (Equiv.swap i j)
local notation "B'" => (permutedShape B (t))
local notation "P₂'" => (permutedShape (P₂) τ)
local notation "π'" => (permutedBlocks (T := T₀) (B := B) (t) π)
local notation "R₂'" => (permutedBlocks (T := T₀) (B := P₂) τ (R₂))
local notation "I₂" => adjacentPairEmbedding (F := F) B hij
local notation "δ₂" => adjacentPairHalfModulus (T := T₀) B hij

/-- The two charts use the same outer variable, base point, character
and measure. The same factorization of the inducing form works on the
exchanged side by the inverse tensor reindexing in `TargetSlices`. -/
theorem sliceDescent_of_charts [SFinite ν]
    (hc : JacquetChart B (P₂) ψ μ ν (I₂) (δ₂) g χ)
    (hc' : JacquetChart (B') (P₂') ψ μ ν (I₂) (δ₂) g χ)
    {η₂ : Module.Dual ℂ (BlockTensor T₀ (P₂) (R₂))}
    {Ω' : Functionals.{u,v} (B := B') ψ (π')}
    {Γ₂ : Functionals.{u,v} (B := P₂) ψ (R₂)} {Γ₂' : Functionals.{u,v} (B := P₂') ψ (R₂')}
    (hΩ : JacquetFamily F B π ψ μ ω Ω)
    (hΩ' : JacquetFamily F (B') (π') ψ μ (permutedDual π (t) ω) Ω')
    (hΓ : JacquetFamily F (P₂) (R₂) ψ μ η₂ Γ₂)
    (hΓ' : JacquetFamily F (P₂') (R₂') ψ μ (permutedDual (B := P₂) (R₂) τ η₂) Γ₂')
    (ht : ∀ s, TestsOnCell.{u,v} (π := π) ψ μ ω s)
    (ht' : ∀ s, TestsOnCell.{u,v} (B := B') (π := π') ψ μ (permutedDual π (t) ω) s)
    (hω : ∀ s, ∃ α : AdjacentOutsideDual B hij π s, ∀ x, ω x = η₂ (adjacentPairSliceValue B hij π s α x)) :
    SliceDescent.{u,v} (π := π) hij Ω Ω' Γ₂ Γ₂' := by
  intro s
  let z₂ := adjacentPairParameter B hij s
  let s' := permutedParameter (B := B) (t) s
  let z₂' := permutedParameter (B := P₂) τ z₂
  obtain ⟨α, hα⟩ := hω s
  obtain ⟨A, hA, ha⟩ := ht s
  obtain ⟨A', hA', ha'⟩ := ht' s'
  refine ⟨α, fun f f' r hr he => ?_⟩
  refine SliceMatch.compare.{u,v} (π := π) hij s α Γ₂ Γ₂' Ω Ω' hA hA' ?_ (f := f) (f' := f')
    ⟨r, hr, he⟩
  rintro a b hfa hfb ⟨q, hq, eq⟩
  have hs := JacquetChart.eval.{u,v} (B := B) (Q := P₂) (π := π) (ρ := R₂) (s := s) (z := z₂)
    hc hΩ hΓ a (fun y => adjacentPairSlice B hij π s α (g y) a) (ha a hfa) (by
      intro y h
      rw [adjacentPairSlice_eval, map_smul, smul_eq_mul, hα]
      rfl)
  have hs' := JacquetChart.eval.{u,v} (B := B') (Q := P₂') (π := π') (ρ := R₂') (s := s') (z := z₂')
    hc' hΩ' hΓ' b (fun y => q (g y)) (ha' b hfb) (by
      intro y h
      simp only [permutedDual, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hα, ← smul_eq_mul, ← map_smul, hq])
  refine hs'.symm.trans (Eq.trans ?_ hs)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => congrArg (fun c : ℂ => c * (χ y : ℂ)) (eq (g y))

end Langlands.Endoscopy.GenericIntertwining.BlockLine
