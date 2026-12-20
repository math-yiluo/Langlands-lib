import Langlands.Endoscopy.GenericIntertwining.BlockChamberProduct
import Langlands.Endoscopy.GenericIntertwining.BlockWhittakerReindex
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.BlockCoefficientStatement

/-! # Reduction of the GL chamber identity to adjacent exchanges -/

noncomputable section

set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis _root_.Polynomial
open BlockModels Whittaker MeasureTheory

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
local notation "U₀" => upperUnipotent N F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex N
variable {σ τ : Equiv.Perm (Fin B.length)}

/-- Chamber comparison with the three scalar tables supplied independently
of the presentation and the permuted inducing functional prescribed exactly. -/
def HasCoefficient (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (w : Equiv.Perm (Fin B.length)) (π : Blocks.{u,max u v} T₀ B) : Prop :=
  ∀ (ω : Module.Dual ℂ (BlockTensor T₀ B π)), ω ≠ 0 →
    ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation →
  ∀ (Ω : Functionals.{u,v} ψ π) (Ω' : Functionals.{u,v} ψ (permutedBlocks w π)),
    JacquetFamily F B π ψ ν.val.measure ω Ω →
    JacquetFamily F (permutedShape B w) (permutedBlocks w π) ψ ν.val.measure
      (permutedDual π w ω) Ω' →
  ∀ (L D : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ),
    IsInversionPairFactors.{u,v} F ψ ν w π L e →
    (∀ a ∈ permutationInversions B.length w, IsBlockPairLPolynomial.{u,v} F ψ ν
      (contragredientBlock π a.1) (π a.2) (D a.1 a.2)) →
    IntegralComparison.{u,v} ν w π L D e Ω Ω'

/-- The identity has no inversions. Uniqueness identifies the two Jacquet families. -/
theorem HasCoefficient.one : HasCoefficient.{u,v} ν 1 π := by
  intro ω _ _ Ω Ω' hΩ hΩ' L D e _ _
  rw [permutedDual_one] at hΩ'
  have he : Ω = Ω' := hΩ.unique hΩ'
  have hi : permutationInversions B.length 1 = ∅ := by
    ext a
    simp [mem_permutationInversions_iff]
    exact le_of_lt
  refine ⟨0, fun s _ J hJ f => ?_⟩
  have hj := intertwiningIntegral_one (T := T₀) (B := B) ν.val.measure π s J hJ
  rw [hi, Finset.prod_empty, one_mul, hj, he]
  rfl

/-- The intermediate Jacquet family exists for the transported nonzero
functional. The two coefficient laws can therefore use exactly the same family. -/
theorem HasCoefficient.mul (hj : JacquetExistence.{u,max u v})
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (h₁ : HasCoefficient.{u,v} ν σ π)
    (h₂ : HasCoefficient.{u,v} (B := permutedShape B σ) ν τ (permutedBlocks σ π)) :
    HasCoefficient.{u,v} ν (τ * σ) π := by
  intro ω hn hω Ω Ω'' hΩ hΩ'' L D e hf hd
  have hn' := permutedDual_ne_zero π σ ω hn
  have hω' := permutedDual_mem π σ ω ψ.complex hω
  obtain ⟨Ω', hΩ'⟩ := hj F (permutedShape B σ) (permutedBlocks σ π) ψ ν.val.measure
    (permutedDual π σ ω) (fun i => hπ (σ⁻¹ i)) hn' hω'
  erw [← permutedDual_mul π σ τ ω] at hΩ''
  have hs := (split_inversions hlen (fun a =>
    IsBlockPairLPolynomial.{u,v} F ψ ν (π a.1) (contragredientBlock π a.2) (L a.1 a.2) ∧
    IsBlockPairEpsilonFactor.{u,v} F ψ ν (π a.1) (contragredientBlock π a.2) (e a.1 a.2))).mp hf
  have ht := (split_inversions hlen (fun a => IsBlockPairLPolynomial.{u,v} F ψ ν
    (contragredientBlock π a.1) (π a.2) (D a.1 a.2))).mp hd
  exact IntegralComparison.mul.{u,v} (π := π) (σ := σ) (τ := τ) (Ω := Ω)
    (Ω' := Ω') (Ω'' := Ω'') (L := L) (D := D) (e := e) (ν := ν) hlen hπ
    (h₁ ω hn hω Ω Ω' hΩ hΩ' L D e hs.1 ht.1)
    (h₂ _ hn' hω' Ω' Ω'' hΩ' hΩ'' (pullPairs σ L) (pullPairs σ D) (pullPairs σ e) hs.2 ht.2)

/-- The remaining comparisons at fixed rank and measure. Each involves
one adjacent swap, possibly in the presence of other blocks. -/
def AdjacentFor (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) (N : ℕ) : Prop :=
  ∀ (B : BlockShape N) (π : Blocks.{u,max u v} T₀ B),
    (∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) →
    ∀ i j : Fin B.length, i.val + 1 = j.val → HasCoefficient.{u,v} ν (Equiv.swap i j) π

theorem HasCoefficient.of_adjacent (hj : JacquetExistence.{u,max u v})
    (ha : AdjacentFor.{u,v} ν N)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) :
    HasCoefficient.{u,v} ν w π := by
  generalize hn : permutationInversionCount B.length w = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hw : w = 1
    · rw [hw]
      exact HasCoefficient.one
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hw
    let s := Equiv.swap i j
    have he : w * s * s = w := by simp [s, mul_assoc]
    have hcount : permutationInversionCount B.length (w * s) + 1 =
        permutationInversionCount B.length w :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hs : permutationInversionCount B.length s = 1 :=
      permutationInversionCount_simpleReflection hij.symm
    have hlen : permutationInversionCount B.length (w * s * s) =
        permutationInversionCount B.length (w * s) + permutationInversionCount B.length s := by
      rw [he, hs, hcount]
    have ht : HasCoefficient.{u,v} (B := permutedShape B s) ν (w * s) (permutedBlocks s π) :=
      ih _ (show permutationInversionCount B.length (w * s) < n by omega)
        (B := permutedShape B s) (π := permutedBlocks s π) (w := w * s)
        (fun a => hπ (s⁻¹ a)) rfl
    rw [← he]
    exact HasCoefficient.mul hj hlen hπ (ha B π hπ i j hij.symm) ht

/-- Reduction of the full chamber assertion including the identity permutation. -/
theorem chamberCoefficient_of_adjacent (hj : JacquetExistence.{u,max u v})
    (ha : ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
      (ψ : UnitaryAdditiveCharacter F.Carrier)
      (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) (N : ℕ),
      AdjacentFor.{u,v} ν N) : ChamberCoefficient.{u,v} := by
  intro p hp F N B T ψ ν π w hπ ω hn E π' ω' U χ Ω Ω' hΩ hΩ' X
  have hc := HasCoefficient.of_adjacent.{u,v} (B := B) (π := π) (w := w) hj (ha F ψ ν N) hπ
  exact hc ω.val hn ω.property Ω Ω' hΩ hΩ' X.L X.D X.e X.presentation.factors X.dual

end Langlands.Endoscopy.GenericIntertwining.BlockLine
