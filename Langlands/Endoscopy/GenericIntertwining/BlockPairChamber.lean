import Langlands.Endoscopy.GenericIntertwining.BlockChamberReduction
import Langlands.Endoscopy.GenericIntertwining.TwoBlockCoefficientStatement
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentSlice

/-! # The two-block integral for a pair of adjacent blocks -/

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

/-- Take a chamber common to the coefficient equation and the defining
integral. This allows one to choose an operator on the pair for every
ambient parameter in the pulled back chamber. -/
def Realized (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (w : Equiv.Perm (Fin B.length)) (π : Blocks.{u,max u v} T₀ B)
    (Ω : Functionals.{u,v} ψ π) (Ω' : Functionals.{u,v} ψ (permutedBlocks w π))
    (C : (Fin B.length → ℂ) → ℂ) : Prop :=
  ∃ c : ℝ, ∀ s, Chamber w c s →
    ∃ J : InducedMap T₀ B π s (permutedBlocks w π) (permutedParameter w s),
      IsIntertwiningIntegral ν.val.measure w π s J ∧
      ∀ f : induced T₀ B π s,
        C s * (Ω' (permutedParameter w s)).val (source F (permutedShape B w) (permutedBlocks w π)
          (permutedParameter w s) (J f)) = (Ω s).val (source F B π s f)

theorem IntegralComparison.realized (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    {L D : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {Ω : Functionals.{u,v} ψ π} {Ω' : Functionals.{u,v} ψ (permutedBlocks w π)}
    (h : IntegralComparison.{u,v} ν w π L D e Ω Ω') :
    Realized.{u,v} ν w π Ω Ω' (fun s => ∏ a ∈ permutationInversions B.length w,
      pairGamma F L D e s a) := by
  obtain ⟨X, _⟩ := Operators.exists_of_tempered.{u,v} ν w hπ
  obtain ⟨c, hc⟩ := X.presentation.integral
  obtain ⟨b, hb⟩ := h
  refine ⟨max c b, fun s hs => ?_⟩
  have hJ := (hc s (hs.mono (le_max_left _ _))).2
  exact ⟨_, hJ, hb s (hs.mono (le_max_right _ _)) _ hJ⟩

private theorem hasCoefficient_of_twoBlock (h : TwoBlockCoefficientStatement.{u,v})
    {k : ℕ} (hk : 0 < k) (hkN : k < N) (hB : B = twoBlock N k hk hkN)
    (hw : HEq w TwoBlock.swap)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered (π i).representation) :
    HasCoefficient.{u,v} ν w π := by
  subst B
  have hw' : w = TwoBlock.swap := eq_of_heq hw
  subst w
  intro ω hn hω Ω Ω' hΩ hΩ' L D e hf hd
  have he : permutationInversions 2 TwoBlock.swap = {(0, 1)} :=
    permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  have hi : (0, 1) ∈ permutationInversions 2 TwoBlock.swap := by
    rw [he]; exact Finset.mem_singleton_self _
  obtain ⟨c, hc⟩ := h F ψ ν N k hk hkN π hπ ⟨ω, hω⟩ hn Ω Ω' hΩ hΩ' L e
    (D (0 : Fin 2) (1 : Fin 2)) hf (hd _ hi)
  refine ⟨c, fun s hs J hJ f => ?_⟩
  erw [he, Finset.prod_singleton]
  exact hc s (hs _ hi) J hJ f

/-- The coefficient statement in the shape used by the adjacent slice. -/
theorem hasCoefficient_twoBlocks (h : TwoBlockCoefficientStatement.{u,v})
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ρ : Blocks.{u,max u v} T₀ (Shahidi.twoBlocks m n hm hn))
    (hρ : ∀ i, (ρ i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered (ρ i).representation) :
    HasCoefficient.{u,v} (B := Shahidi.twoBlocks m n hm hn) ν TwoBlock.swap ρ := by
  refine hasCoefficient_of_twoBlock.{u,v} h hm (Nat.lt_add_of_pos_right hn) ?_ HEq.rfl hρ
  simp [twoBlock, Shahidi.twoBlocks]

variable {i j : Fin B.length} (hij : i.val + 1 = j.val)
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "τ" => TwoBlock.swap

private theorem pair_zero : (ρ) (0 : Fin 2) = π i :=
  eq_of_heq (adjacentPairBlocks_apply_heq B hij π 0)

private theorem pair_one : (ρ) (1 : Fin 2) = π j :=
  eq_of_heq (adjacentPairBlocks_apply_heq B hij π 1)

theorem pair_tempered (hπ : ∀ a, (π a).representation.IsIrreducible ∧
    F.canonicalTopologicalData.IsTempered (π a).representation) :
    ∀ a, ((ρ) a).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered ((ρ) a).representation := by
  intro a
  change Fin 2 at a
  fin_cases a
  · erw [pair_zero hij]; exact hπ i
  · erw [pair_one hij]; exact hπ j

private theorem inv_pair : permutationInversions 2 τ = {(0, 1)} :=
  permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl

include hij in
theorem Chamber.pair {c : ℝ} {s : Fin B.length → ℂ}
    (hs : Chamber (Equiv.swap i j) c s) : Chamber τ c (adjacentPairParameter B hij s) := by
  intro a ha
  rw [inv_pair, Finset.mem_singleton] at ha
  subst a
  rw [adjacentPairParameter_apply, adjacentPairParameter_apply]
  apply hs (i, j)
  rw [permutationInversions_adjacentSwap hij]
  exact Finset.mem_singleton_self _

include hij in
theorem pairGamma_adjacent (L D : Fin B.length → Fin B.length → ℂ[X])
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ) (s : Fin B.length → ℂ) :
    (∏ a ∈ permutationInversions 2 τ, pairGamma F (fun _ _ => L i j) (fun _ _ => D i j)
      (fun _ _ => e i j) (adjacentPairParameter B hij s) a) =
    ∏ a ∈ permutationInversions B.length (Equiv.swap i j), pairGamma F L D e s a := by
  rw [inv_pair, permutationInversions_adjacentSwap hij, Finset.prod_singleton,
    Finset.prod_singleton]
  unfold pairGamma
  rw [adjacentPairParameter_apply, adjacentPairParameter_apply]
  rfl

/-- The actual pair integral and the coefficient equation with the factors
read from the ambient tables. No choice of operator is required as input. -/
theorem realized_pair (h : TwoBlockCoefficientStatement.{u,v})
    (hπ : ∀ a, (π a).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π a).representation)
    (ω : Module.Dual ℂ (BlockTensor T₀ (Q) (ρ))) (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent (Q)) (leviWhittakerCharacter (Q) ψ.complex)
      (leviTensor T₀ (Q) (ρ) 0).representation)
    (Ω : Functionals.{u,v} (B := Q) ψ (ρ)) (Ω' : Functionals.{u,v} (B := permutedShape (Q) τ) ψ (permutedBlocks (B := Q) τ (ρ)))
    (hΩ : JacquetFamily F (Q) (ρ) ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F (permutedShape (Q) τ) (permutedBlocks (B := Q) τ (ρ)) ψ ν.val.measure
      (permutedDual (B := Q) (ρ) τ ω) Ω')
    (L D : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (hf : IsInversionPairFactors.{u,v} F ψ ν (Equiv.swap i j) π L e)
    (hd : ∀ a ∈ permutationInversions B.length (Equiv.swap i j), IsBlockPairLPolynomial.{u,v}
      F ψ ν (contragredientBlock π a.1) (π a.2) (D a.1 a.2)) :
    Realized.{u,v} (B := Q) ν τ (ρ) Ω Ω' (fun z => ∏ a ∈ permutationInversions 2 τ,
      pairGamma F (fun _ _ => L i j) (fun _ _ => D i j) (fun _ _ => e i j) z a) := by
  have hi : (i, j) ∈ permutationInversions B.length (Equiv.swap i j) := by
    rw [permutationInversions_adjacentSwap hij]; exact Finset.mem_singleton_self _
  have ht := pair_tempered (π := π) hij hπ
  have hc := hasCoefficient_twoBlocks.{u,v} (ν := ν) h (B.positive i) (B.positive j) (ρ) ht
  refine IntegralComparison.realized.{u,v} (B := Q) (π := ρ) (w := τ) (ν := ν)
    (L := fun _ _ => L i j) (D := fun _ _ => D i j) (e := fun _ _ => e i j) ht
    (hc ω hn hω Ω Ω' hΩ hΩ' _ _ _ ?_ ?_)
  · intro a ha
    erw [inv_pair, Finset.mem_singleton] at ha
    subst a
    unfold contragredientBlock
    erw [pair_zero (π := π) hij, pair_one (π := π) hij]
    exact hf _ hi
  · intro a ha
    erw [inv_pair, Finset.mem_singleton] at ha
    subst a
    unfold contragredientBlock
    erw [pair_zero (π := π) hij, pair_one (π := π) hij]
    exact hd _ hi

end Langlands.Endoscopy.GenericIntertwining.BlockLine
