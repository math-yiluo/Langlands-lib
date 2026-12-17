import Langlands.Endoscopy.GenericIntertwining.PairTable
import Langlands.Endoscopy.GenericIntertwining.InversionProduct
import Langlands.Endoscopy.GenericIntertwining.PinnedPairTransportStatement

/-! # The inversion scalar for ordered GL blocks -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Classification TwoBlock
open HarmonicAnalysis _root_.Polynomial

universe u v z

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : IsTopologicalRing F.Carrier :=
  NormalizedIntertwining.isTopologicalRing F.canonicalTopologicalData
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

/-- The scalar `A` of AGIKMS §2.4 in reciprocal-polynomial form. The
second polynomial at `(i,j)` is for the dual pair `πᵢᵛ × πⱼ`. -/
def blockRatio (F : PadicField.{u} p) {m : ℕ} (L D : Fin m → Fin m → ℂ[X])
    (a : Fin m × Fin m) : ℂ :=
  reciprocal F (L a.1 a.2) 1 / reciprocal F (D a.1 a.2) 1

namespace PairTable

variable {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {N : ℕ} {B : BlockShape N} {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {P L D : Fin B.length → Fin B.length → ℂ[X]}
    {e : Fin B.length → Fin B.length → ℂˣ × ℤ} {w : Equiv.Perm (Fin B.length)}

/-- The nonzero L-value at one, as a unit. -/
def weight (h : PairTable.{u,v} F ψ ν π P) (i j : Fin B.length) : ℂˣ :=
  (Units.mk0 (reciprocal F (P i j) 1) (h.shifted i j))⁻¹

theorem weight_eq (h : PairTable.{u,v} F ψ ν π P) (i j : Fin B.length) :
    (h.weight i j : ℂ) = (reciprocal F (P i j) 1)⁻¹ := by
  simp [weight]

/-- Identify the maximal scalars on just the inversion set. Values of `L`
and `D` elsewhere are immaterial. -/
theorem ratios (h : PairTable.{u,v} F ψ ν π P)
    (hL : IsInversionPairFactors.{u,v} F ψ ν w π L e)
    (hD : ∀ a ∈ permutationInversions B.length w, IsBlockPairLPolynomial.{u,v} F ψ ν
      (contragredientBlock π a.1) (π a.2) (D a.1 a.2)) :
    (∏ a ∈ permutationInversions B.length w, blockRatio F L D a) =
      (InversionProduct.ratios (M := ℂˣ) w h.weight).val := by
  unfold InversionProduct.ratios
  rw [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro a ha
  have h₁ := (hL a ha).1.unique (h.pair a.1 a.2)
  have h₂ := (hD a ha).unique (swap (h.pair a.2 a.1))
  rw [blockRatio, h₁, h₂, Units.val_div_eq_div_val, weight_eq, weight_eq, inv_div_inv]

/-- Ordinary stability of the blocks suffices for cancellation. -/
theorem stable (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (π (w i)))
    (hL : IsInversionPairFactors.{u,v} F ψ ν w π L e)
    (hD : ∀ a ∈ permutationInversions B.length w, IsBlockPairLPolynomial.{u,v} F ψ ν
      (contragredientBlock π a.1) (π a.2) (D a.1 a.2)) :
    (∏ a ∈ permutationInversions B.length w, blockRatio F L D a) = 1 := by
  obtain ⟨P, h⟩ := exists_of_tempered.{u,v} ν (π := π) hπ
  rw [h.ratios hL hD, InversionProduct.stable w h.weight]
  · rfl
  intro i j _
  have ht := transport.{u,v} (hw i) (hw j) (h.pair i j)
  have he := (h.pair (w i) (w j)).unique ht
  apply Units.ext
  rw [weight_eq, weight_eq, he]

/-- Twisted stability compares the original block at `i` with the pinned
pullback at `rev (w i)`. The ranks need only agree under this matching. -/
theorem twisted (hθ : PinnedPairTransport.{u,v,z}) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev)))
    (hL : IsInversionPairFactors.{u,v} F ψ ν w π L e)
    (hD : ∀ a ∈ permutationInversions B.length w, IsBlockPairLPolynomial.{u,v} F ψ ν
      (contragredientBlock π a.1) (π a.2) (D a.1 a.2)) :
    (∏ a ∈ permutationInversions B.length w, blockRatio F L D a) = 1 := by
  obtain ⟨P, h⟩ := exists_of_tempered.{u,v} ν (π := π) hπ
  rw [h.ratios hL hD, InversionProduct.twisted w h.weight]
  · rfl
  intro i j _
  have ht := transport.{u,v} (hw i) (hw j) (h.pair i j)
  have ht' := hθ F c hc hcont ψ ν (B.positive (w j).rev) (B.positive (w i).rev)
    (π (w j).rev) (π (w i).rev) (P (w j).rev (w i).rev)
    (hπ _).1 (hπ _).2 (hπ _).1 (hπ _).2 (h.pair _ _)
  have he := ht'.unique ht
  apply Units.ext
  rw [weight_eq, weight_eq, he]

end PairTable

end Langlands.Endoscopy.GenericIntertwining
