import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHermitianPairing
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHermitianTransposeProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHermitianDualProof

/-! # Irreducibility of a segment product from opposite quotients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A nonzero induction of centered segment quotients is irreducible if it and
its reflection are quotients of the decreasing fine induction and the reflected
reversal of that induction, respectively. -/
def CenteredSegmentOppositeQuotientsFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin m → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    ∀ (B : BlockShape (∑ i, (k i + 1) * (n i + 1))) (δ : Blocks F B) (s : Fin B.length → ℂ),
      (∀ j, (δ j).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ j) t) →
      Antitone (fun j => (s j).re) →
      Nontrivial (inducedKFinite J x) →
      (∃ A : InducedMap δ s J x, Function.Surjective A.1) →
      (∃ D : InducedMap (permutedBlocks (B := B) Fin.revPerm δ)
          (fun j => -star (permutedParameter (B := B) Fin.revPerm s j)) J (fun i => -star (x i)),
        Function.Surjective D.1) →
      IsIrreducibleGKModule (inducedRep J x) (inducedLie J x)

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 1800000 in
private theorem centeredSegmentOppositeQuotientsFor_of
    (hDual : SegmentQuotientHermitianDualFor F S)
    (hTranspose : InducedHermitianTransposeFor F) (hKernel : ReverseInducedKernelFor F S)
    (hPair : ∀ {d : ℕ} {δ : Block F d} {t : ℝ}, δ.IsIrreducibleAdmissible →
      IsDiscreteSeriesBlock S δ t → HasBlockHermitianPairing δ δ) :
    CenteredSegmentOppositeQuotientsFor F S := by
  intro m n k π J x hπ hJ B δ s hδ hs hnz hSurj hDualSurj
  let C := segmentBlockShape n k
  let B' := permutedShape B Fin.revPerm
  let δ' := permutedBlocks (B := B) Fin.revPerm δ
  let s' := permutedParameter (B := B) Fin.revPerm s
  have hJp (i : Fin m) : HasBlockHermitianPairing (J i) (J i) := by
    refine hDual (n i + 1) (n i).succ_pos (π i) (hπ i).1 (hπ i).2
      (k i) _ rfl (-(k i : ℝ) / 2) (J i) (J i) (hJ i) ?_
    rw [show -(-(k i : ℝ) / 2) - (k i : ℝ) = -(k i : ℝ) / 2 by ring]
    exact hJ i
  have hδp (j : Fin B'.length) : HasBlockHermitianPairing (δ' j) (δ' j) := by
    obtain ⟨t, ht⟩ := (hδ (Fin.revPerm⁻¹ j)).2
    exact hPair (hδ (Fin.revPerm⁻¹ j)).1 ht
  obtain ⟨E, hE⟩ := hTranspose _ B' C δ' δ' J J
    (fun j => ⟨(hδ (Fin.revPerm⁻¹ j)).1, (hδ (Fin.revPerm⁻¹ j)).1, hδp j⟩)
    (fun i => ⟨(hJ i).1, (hJ i).1, hJp i⟩) s' x hDualSurj
  obtain ⟨A, hA⟩ := hSurj
  let T : InducedMap δ s δ' s' := HarishChandraPair.coefficientIntertwinersComp A E
  obtain ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  refine ⟨hnz, fun W hWK hWL => ?_⟩
  by_cases hW : W = ⊤
  · exact Or.inr hW
  left
  let U := W.comap A.1
  have hU : IsGKSubmodule (inducedRep δ s) (inducedLie δ s) U := by
    constructor
    · intro a f hf
      change A.1 (inducedRep δ s a f) ∈ W
      rw [hAK]
      exact hWK a _ hf
    · intro X f hf
      change A.1 (inducedLie δ s X f) ∈ W
      rw [hAL]
      exact hWL X _ hf
  have hUproper : U ≠ ⊤ := by
    intro htop
    apply hW
    apply eq_top_iff.mpr
    intro g _
    obtain ⟨f, rfl⟩ := hA g
    change f ∈ U
    rw [htop]
    exact Submodule.mem_top
  have hvanish := hKernel _ B δ hδ s hs T U hU hUproper
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨f, rfl⟩ := hA g
  have hz : T.1 f = 0 := LinearMap.mem_ker.mp (hvanish hg)
  change E.1 (A.1 f) = 0 at hz
  rw [hE (hz.trans (map_zero E.1).symm)]
  exact Submodule.zero_mem _

/-- The opposite-quotient criterion over the real and complex fields. -/
def CenteredSegmentOppositeQuotientsStatement : Prop :=
  CenteredSegmentOppositeQuotientsFor ℝ realParameterSystem ∧
    CenteredSegmentOppositeQuotientsFor ℂ complexParameterSystem

theorem centeredSegmentOppositeQuotients : CenteredSegmentOppositeQuotientsStatement :=
  ⟨centeredSegmentOppositeQuotientsFor_of segmentQuotientHermitianDual.1
      inducedHermitianTranspose.1 reverseInducedKernel.1 (fun hδ ht => realDiscreteSeries_hasSelfPairing hδ ht),
    centeredSegmentOppositeQuotientsFor_of segmentQuotientHermitianDual.2
      inducedHermitianTranspose.2 reverseInducedKernel.2
      (fun hδ ht => complexDiscreteSeries_hasSelfPairing hδ ht)⟩

end Langlands.NormalizedIntertwining.Archimedean
