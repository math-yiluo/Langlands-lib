import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairSingletonInduction

/-! # The real centered pair swap off the lattice -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint PairQuotient swapPair swappedDiscreteBlocks swappedSegmentQuotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private pairQuotient_relabel swapBlocks_mul_self from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairSingletonInduction
open private segmentParameter_reflection segmentOwner_reversal surjection_of_heq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction
open private realizes_centered_segmentReversal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage
open private segmentReversal_nonnegativeInversions from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem offLattice_reflection {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hx : RealCenteredPairOffLattice k x t) :
    RealCenteredPairOffLattice k (fun i => -star (x i)) t := by
  intro i j hne z hz
  apply hx j i hne.symm (z + (k i : ℤ) - (k j : ℤ))
  push_cast
  simp only [lowerEndpoint, Complex.neg_re, Complex.star_def, Complex.conj_re] at hz ⊢
  linarith

private theorem offLattice_swap {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hx : RealCenteredPairOffLattice k x t) : RealCenteredPairOffLattice (swapPair k) (swapPair x) (swapPair t) :=
  fun i j hne => hx (swapBlocks⁻¹ i) (swapBlocks⁻¹ j) ((swapBlocks⁻¹).injective.ne hne)

set_option maxHeartbeats 2400000 in
private theorem realCenteredPair_nontrivial (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock realParameterSystem (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) :
    Nontrivial (inducedKFinite J x) := by
  let B := segmentShape n k
  let π := segmentBlocks (n := n) k δ
  let s := segmentParameter k x
  let a : ℝˣ := 1
  let w := segmentReversal k
  have hπ (j : Fin B.length) := hδ ((segmentPosition k).symm j).1
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions realDiscreteInversionHolomorphy
    (B := B) a π hπ w s (segmentReversal_nonnegativeInversions k x)
  obtain ⟨E, _, hED⟩ := realizes_centered_segmentReversal realDiscreteSeriesSegmentRealization
    a n k δ hδ J hJ x
  by_contra hnz
  have hsub : Subsingleton (inducedKFinite J x) := not_nontrivial_iff_subsingleton.mp hnz
  have hzero : E.1 = 0 := LinearMap.ext fun f => by rw [hsub.elim f 0]; simp
  have hDzero : LinearMap.range D.1 = ⊥ := by rw [← hED D hD, hzero, LinearMap.range_zero]
  exact discreteSeriesNormalizedNonvanishing.1 a _ B π hπ w s D hD
    (Subtype.ext (LinearMap.range_eq_bot.mp hDzero))

private theorem inducedNontrivial_transport {N M : ℕ} {B : BlockShape N} {C : BlockShape M}
    {π : Blocks ℝ B} {τ : Blocks ℝ C} {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    (hN : N = M) (hB : HEq B C) (hπ : HEq π τ) (hs : HEq s t)
    (h : Nontrivial (inducedKFinite π s)) : Nontrivial (inducedKFinite τ t) := by
  subst M
  obtain rfl := eq_of_heq hB
  cases hπ
  cases hs
  exact h

set_option maxHeartbeats 3200000 in
private theorem realCenteredPair_embed_of_reflection (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock realParameterSystem (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hu : Antitone (fun j => (segmentParameter k x (u j)).re))
    (hQ : PairQuotient n k δ J (fun i => -star (x i))) :
    let B := segmentShape n k
    let C := permutedShape B u⁻¹
    let π₀ := permutedBlocks (B := B) u⁻¹ (segmentBlocks k δ)
    let s₀ := permutedParameter (B := B) u⁻¹ (segmentParameter k x)
    ∃ E : InducedMap J x (permutedBlocks (B := C) Fin.revPerm π₀)
        (permutedParameter (B := C) Fin.revPerm s₀), Function.Injective E.1 := by
  intro B C π₀ s₀
  let R := permutedShape C Fin.revPerm
  let πR := permutedBlocks (B := C) Fin.revPerm π₀
  let sR := permutedParameter (B := C) Fin.revPerm s₀
  let xDual : Fin 2 → ℂ := fun i => -star (x i)
  let uDual := segmentReversal k * u * Fin.revPerm
  have hJp (i : Fin 2) : HasBlockHermitianPairing (J i) (J i) := by
    refine segmentQuotientHermitianDual.1 (n i + 1) (n i).succ_pos (δ i) (hδ i).1 (hδ i).2
      (k i) _ rfl (-(k i : ℝ) / 2) (J i) (J i) (hJ i) ?_
    rw [show -(-(k i : ℝ) / 2) - (k i : ℝ) = -(k i : ℝ) / 2 by ring]
    exact hJ i
  have hπR (j : Fin R.length) : (πR j).IsIrreducibleAdmissible ∧
      ∃ v, IsDiscreteSeriesBlock realParameterSystem (πR j) v :=
    hδ ((segmentPosition k).symm ((u⁻¹)⁻¹ (Fin.revPerm⁻¹ j))).1
  have hπp (j : Fin R.length) : HasBlockHermitianPairing (πR j) (πR j) := by
    obtain ⟨v, hv⟩ := (hπR j).2
    exact realDiscreteSeries_hasSelfPairing (hπR j).1 hv
  refine inducedHermitianTranspose.1 _ R (segmentBlockShape n k) πR πR J J
    (fun j => ⟨(hπR j).1, (hπR j).1, hπp j⟩) (fun i => ⟨(hJ i).1, (hJ i).1, hJp i⟩) sR x ?_
  have hpar (j : Fin C.length) : segmentParameter k xDual (uDual j) =
      -star (segmentParameter k x (u (Fin.revPerm j))) := segmentParameter_reflection k x _
  have huDual : Antitone (fun j => (segmentParameter k xDual (uDual j)).re) := by
    intro i j hij
    simp only [hpar, Complex.neg_re, Complex.star_def, Complex.conj_re]
    exact neg_le_neg (hu (Fin.rev_anti hij))
  have howner (j : Fin C.length) : ((segmentPosition k).symm ((uDual⁻¹)⁻¹ j)).1 =
      ((segmentPosition k).symm ((u⁻¹)⁻¹ (Fin.revPerm⁻¹ j))).1 := by
    simp only [inv_inv]
    exact segmentOwner_reversal k (u (Fin.revPerm j))
  apply surjection_of_heq (B := permutedShape B uDual⁻¹)
    (δ := permutedBlocks (B := B) uDual⁻¹ (segmentBlocks k δ))
    (s := permutedParameter (B := B) uDual⁻¹ (segmentParameter k xDual))
  · exact BlockShape.ext_of_size rfl fun j => congrArg (fun i => n i + 1) (howner j)
  · refine Function.hfunext rfl fun j j' hj => ?_
    obtain rfl := eq_of_heq hj
    change HEq (δ ((segmentPosition k).symm ((uDual⁻¹)⁻¹ j)).1)
      (δ ((segmentPosition k).symm ((u⁻¹)⁻¹ (Fin.revPerm⁻¹ j))).1)
    rw [howner]
  · apply heq_of_eq
    funext j
    simp only [permutedParameter, inv_inv, sR, s₀]
    exact hpar j
  · exact hQ uDual huDual

set_option maxHeartbeats 3200000 in
private theorem coarseSurjection_of_common_quotients {N : ℕ} {B C D : BlockShape N}
    {π : Blocks ℝ B} {τ : Blocks ℝ C} {τ' : Blocks ℝ D}
    {s : Fin B.length → ℂ} {y : Fin C.length → ℂ} {y' : Fin D.length → ℂ}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (π i) t)
    (hs : Antitone (fun i => (s i).re)) (hnz : Nontrivial (inducedKFinite τ' y'))
    (Q : InducedMap π s τ y) (hQ : Function.Surjective Q.1)
    (Q' : InducedMap π s τ' y') (hQ' : Function.Surjective Q'.1)
    (E : InducedMap τ y (permutedBlocks Fin.revPerm π) (permutedParameter Fin.revPerm s))
    (hE : Function.Injective E.1) :
    ∃ T : InducedMap τ' y' τ y, Function.Surjective T.1 := by
  let _ : Nontrivial (inducedKFinite τ' y') := hnz
  obtain ⟨hQK, hQL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp Q.2
  obtain ⟨hQ'K, hQ'L⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp Q'.2
  have hStable : IsGKSubmodule (inducedRep π s) (inducedLie π s) (LinearMap.ker Q'.1) := by
    constructor
    · intro k f hf
      exact LinearMap.mem_ker.mpr (by rw [hQ'K, LinearMap.mem_ker.mp hf, map_zero])
    · intro X f hf
      exact LinearMap.mem_ker.mpr (by rw [hQ'L, LinearMap.mem_ker.mp hf, map_zero])
  have hProper : LinearMap.ker Q'.1 ≠ ⊤ := by
    intro heq
    obtain ⟨g, hg⟩ := exists_ne (0 : inducedKFinite τ' y')
    obtain ⟨f, rfl⟩ := hQ' g
    apply hg
    apply LinearMap.mem_ker.mp
    rw [heq]
    exact Submodule.mem_top
  let A : InducedMap π s (permutedBlocks Fin.revPerm π) (permutedParameter Fin.revPerm s) :=
    HarishChandraPair.coefficientIntertwinersComp Q E
  have hKer : LinearMap.ker Q'.1 ≤ LinearMap.ker Q.1 := by
    intro f hf
    have hz := LinearMap.mem_ker.mp (reverseInducedKernel.1 N B π hπ s hs A _ hStable hProper hf)
    change E.1 (Q.1 f) = 0 at hz
    exact LinearMap.mem_ker.mpr (hE (hz.trans (map_zero E.1).symm))
  let L := Q'.1.liftOfSurjective hQ' ⟨Q.1, hKer⟩
  have hL (f : inducedKFinite π s) : L (Q'.1 f) = Q.1 f :=
    LinearMap.equivOfSurjective_apply hQ' hKer
  refine ⟨⟨L, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · intro k g
    obtain ⟨f, rfl⟩ := hQ' g
    rw [← hQ'K, hL, hQK, hL]
  · intro X g
    obtain ⟨f, rfl⟩ := hQ' g
    rw [← hQ'L, hL, hQL, hL]
  · intro g
    obtain ⟨f, rfl⟩ := hQ g
    exact ⟨Q'.1 f, hL f⟩

/-- For a real centered pair off the lattice, the reversed coarse product
surjects onto the original product. -/
def RealCenteredPairOffLatticeSwapStatement : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    RealCenteredPairOffLattice k x t →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Surjective T.1

set_option maxHeartbeats 4400000 in
theorem realCenteredPairOffLatticeSwap : RealCenteredPairOffLatticeSwapStatement := by
  intro n k δ J x t hδ hJ hx
  let u := Tuple.sort (fun j => -(segmentParameter k x j).re)
  have hu : Antitone (fun j => (segmentParameter k x (u j)).re) :=
    fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -(segmentParameter k x j).re) h)
  let B := segmentShape n k
  let C := segmentBlockShape n k
  let s₀ := permutedParameter (B := B) u⁻¹ (segmentParameter k x)
  let π₀ := permutedBlocks (B := B) u⁻¹ (segmentBlocks k δ)
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  have hδExist (i : Fin 2) : (δ i).IsIrreducibleAdmissible ∧
      ∃ v, IsDiscreteSeriesBlock realParameterSystem (δ i) v := ⟨(hδ i).1, t i, (hδ i).2⟩
  have hδ' (i : Fin 2) := hδ (swapBlocks⁻¹ i)
  have hJ' (i : Fin 2) := hJ (swapBlocks⁻¹ i)
  have hπ₀ (j : Fin B.length) := hδExist ((segmentPosition k).symm ((u⁻¹)⁻¹ j)).1
  have hs₀ : Antitone (fun j => (s₀ j).re) := by
    change Antitone (fun j => (segmentParameter k x ((u⁻¹)⁻¹ j)).re)
    rwa [inv_inv]
  obtain ⟨Q, hQ⟩ := realCenteredPairOffLatticeQuotient n k δ J x t hδ hJ hx u hu
  have hS := realCenteredPairOffLatticeQuotient (swapPair n) (swapPair k) (swappedDiscreteBlocks δ)
    J' x' (swapPair t) hδ' hJ' (offLattice_swap hx)
  obtain ⟨Q', hQ'⟩ := pairQuotient_relabel n k δ J x swapBlocks (by
    rw [swapBlocks_mul_self]
    exact hS) u hu
  have hRev := realCenteredPairOffLatticeQuotient n k δ J (fun i => -star (x i))
    t hδ hJ (offLattice_reflection hx)
  obtain ⟨E, hE⟩ := realCenteredPair_embed_of_reflection n k δ J x hδExist hJ u hu hRev
  have hnz' := realCenteredPair_nontrivial (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x'
    (fun i => hδExist (swapBlocks⁻¹ i)) hJ'
  obtain ⟨hN, hC, hCoeffs, hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  exact coarseSurjection_of_common_quotients (π := π₀) (s := s₀) hπ₀ hs₀
    (inducedNontrivial_transport hN hC hCoeffs hParams hnz') Q hQ Q' hQ' E hE

end Langlands.NormalizedIntertwining.Archimedean
