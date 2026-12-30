import Langlands.Endoscopy.CoTempered.CoTemperedHalfShift
import Langlands.Endoscopy.CoTempered.MixedMiddleFactors
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # The normalized value on the split middle induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe u t l

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N}

local notation "𝕋" => F.canonicalTopologicalData

private def regularExchange (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (P : letI := F.canonicalTopologicalData.topology;
      SmoothRep.{0,u,max u l} ℂ (GeneralLinear a F.Carrier))
    (Q : letI := F.canonicalTopologicalData.topology;
      SmoothRep.{0,u,max u l} ℂ (GeneralLinear b F.Carrier)) (x y : ℂ) : Prop :=
  IsNormalizedHolomorphicAt.{u,l} F ψ ν (Equiv.swap 0 1)
    (rankOneBlocks (T := F.canonicalTopologicalData) ha hb P Q) ![x, y] ∧
  IsNormalizedHolomorphicAt.{u,l} F ψ ν (Equiv.swap 0 1)
    (rankOneBlocks (T := F.canonicalTopologicalData) hb ha Q P) ![y, x]

private theorem bijectiveValue_of_inversions
    (π : NormalizedIntertwining.Blocks.{u,max u l} 𝕋 B)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IsIrreducible ∧ (π i).IsAdmissible)
    (hpairs : ∀ i j, (i,j) ∈ permutationInversions B.length σ →
      regularExchange.{u,l} F ψ ν (B.positive i) (B.positive j) (π i) (π j) (s i) (s j)) :
    ∃ A, IsNormalizedValue.{u,l} F ψ ν σ π s A ∧ Function.Bijective A := by
  have h : IsNormalizedHolomorphicAt.{u,l} F ψ ν σ π s :=
    normalizedHolomorphic_of_rankOneInversions π hπ σ s (fun _ hij => (hpairs _ _ hij).1)
  have hi : IsNormalizedHolomorphicAt.{u,l} F ψ ν (B := permutedShape B σ) σ⁻¹
      (permutedBlocks σ π) (permutedParameter σ s) := by
    refine normalizedHolomorphic_of_rankOneInversions (B := permutedShape B σ)
      (permutedBlocks σ π) (fun i => hπ (σ⁻¹ i)) _ _ ?_
    rintro ⟨i,j⟩ hij
    obtain ⟨hlt, hlt'⟩ := (mem_permutationInversions_iff _ _ _).mp hij
    refine (hpairs (σ⁻¹ j) (σ⁻¹ i) ?_).2
    refine (mem_permutationInversions_iff _ _ _).mpr ⟨hlt', ?_⟩
    change σ (σ.symm i) < σ (σ.symm j)
    rw [σ.apply_symm_apply i, σ.apply_symm_apply j]
    exact hlt
  have hii : IsNormalizedHolomorphicAt.{u,l} F ψ ν
      (B := permutedShape (permutedShape B σ) σ⁻¹) σ
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s)) := by
    refine (holomorphic_iff_of_block_data_eq (B := B)
      (D := permutedShape (permutedShape B σ) σ⁻¹) (π := π) (σ := σ) (s := s)
      rfl rfl ?_ ?_ ?_ ?_).mp h
    · intro i
      change B.size i = B.size (σ⁻¹ (σ⁻¹⁻¹ i))
      simp
    · intro i
      change HEq (π i) (π (σ⁻¹ (σ⁻¹⁻¹ i)))
      rw [show σ⁻¹ (σ⁻¹⁻¹ i) = i by simp]
    · intro i; rfl
    · intro i
      change s i = s (σ⁻¹ (σ⁻¹⁻¹ i))
      simp
  obtain ⟨P, hP, hs⟩ := h
  have hv : IsNormalizedValue.{u,l} F ψ ν σ π s (P.value s) := ⟨P, hP, hs, rfl⟩
  exact ⟨P.value s, hv, normalizedValue_bijective_of_inverse_holomorphic normalizedCocycle
    ψ ν π hπ σ s hi hii _ hv⟩

private theorem bijectiveValue_of_refinedPairs (S : BlockRefinement B)
    (σ : Equiv.Perm (Fin B.length)) (δ : ∀ i, NormalizedIntertwining.Blocks.{u,max u l} 𝕋 (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      (δ i j).representation.IsIrreducible ∧ (δ i j).IsAdmissible)
    (hpairs : ∀ i j, (i,j) ∈ permutationInversions B.length σ → ∀ k m,
      regularExchange.{u,l} F ψ ν ((S i).positive k) ((S j).positive m)
        (δ i k) (δ j m) (v i k) (v j m)) :
    ∃ A, IsNormalizedValue.{u,l} F ψ ν (refinedPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) (refinedParameter B S v 0) A ∧
      Function.Bijective A := by
  let f := (B.flattenBlockEquiv S).symm
  refine bijectiveValue_of_inversions _ _ _ (fun i => hδ (f i).1 (f i).2) ?_
  intro i j hij
  have hout : ((f i).1, (f j).1) ∈ permutationInversions B.length σ := by
    apply (mem_refinedPermutationInversions_iff B S σ (f i) (f j)).mp
    simpa only [f, Equiv.apply_symm_apply] using hij
  simp only [refinedParameter, Pi.zero_apply, zero_add]
  exact hpairs _ _ hout (f i).2 (f j).2

end

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}

/-- The parameter identification transports admissibility from the automorphic object. -/
theorem ArthurRow.isAdmissible {m : ℕ} {d : Fin m → ℕ}
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    (P : ArthurRow.{u,t,l} σ hσ ψW c Y) :
    letI := (fieldData F E).topology; P.rep.IsAdmissible := by
  let := (fieldData F E).topology
  obtain ⟨_, _, A, _, ⟨e⟩⟩ := P.parameter
  exact isAdmissible_of_equiv e A.property.2

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Exchange a complementary row with the two shifted copies of the base row.
The result is on the flattened induction after the pinned pullback. -/
theorem exists_bijective_middleFineValue
    (hshift : CoTemperedHalfShiftStatement.{u,t,l})
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
    (hc : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    {m n : ℕ} {d : Fin m → ℕ} {e : Fin n → ℕ}
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
    (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (e j))
    (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hX : ∀ i, TemperedA (X i)) (hY : ∀ j, TemperedA (Y j))
    (R : ArthurRow.{u,t,l} σ hσ ψW c (fun i => swapRep (X i)))
    (P : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (Y j)))
    {b N : ℕ} (ha : 0 < ∑ j, e j) (hb : 0 < b) (h : (∑ j, e j) + b = N)
    (hr : 0 < ∑ i, d i) (h₀ : (∑ i, d i) + ∑ i, d i = b) :
    let B := (BlockShape.ofPair _ _ ha hb h).reverse
    let S := middleRefinement ha hb h hr h₀
    let δ := middleBlocks.{u,l} ha hb h hr h₀ P.rep R.rep
    let v := middleShifts ha hb h hr h₀
    ∃ A, IsNormalizedValue.{u,l} (E.asPadicField (p := p)) ψW ν
      (refinedPermutation B S (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2)))
      (Parabolic.flattenedSmoothFamily (E.asPadicField (p := p))
        (E.asPadicField (p := p)).canonicalTopologicalData B S δ)
      (refinedParameter B S v 0) A ∧ Function.Bijective A := by
  intro B S δ v
  refine bijectiveValue_of_refinedPairs.{u,l} (F := E.asPadicField (p := p))
    (ψ := ψW) (ν := ν) (B := B) S
    (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2)) δ v ?_ ?_
  · intro i
    fin_cases i
    · intro k
      fin_cases k <;> exact ⟨R.irreducible, R.isAdmissible⟩
    · intro k
      exact ⟨P.irreducible, P.isAdmissible⟩
  · intro i j hij
    have hij' : i = (0 : Fin 2) ∧ j = (1 : Fin 2) := by
      have hijlt : (i : Fin 2) < j := ((mem_permutationInversions_iff _ _ _).mp hij).1
      exact (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) i j hijlt
    obtain ⟨rfl, rfl⟩ := hij'
    intro k m
    have hs := hshift σ hσ ψW ν c hc X Y hd he hX hY R P
    fin_cases k
    · change regularExchange.{u,l} (E.asPadicField (p := p)) ψW ν hr ha R.rep P.rep
        (↑(-(1 / 2) : ℝ)) (↑(0 : ℝ))
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Complex.ofReal_zero]
      exact hs _ (Or.inl rfl)
    · change regularExchange.{u,l} (E.asPadicField (p := p)) ψW ν hr ha R.rep P.rep
        (↑(1 / 2 : ℝ)) (↑(0 : ℝ))
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero]
      exact hs _ (Or.inr rfl)

end
end Langlands.Endoscopy.CoTempered.MixedOperators
