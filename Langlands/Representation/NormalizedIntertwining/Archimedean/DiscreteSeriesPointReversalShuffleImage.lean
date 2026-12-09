import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesNormalizedNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductReductionProof

/-! # Range transport across a square of normalized segment reversals -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem value_of_equal_permutation {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    {s : Fin B.length → ℂ} {σ τ : Equiv.Perm (Fin B.length)}
    (h : σ = τ) {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue S a σ π s A) :
    ∃ U, IsNormalizedValue S a τ π s U ∧
      ∀ f, (U.1 f : Langlands.GeneralLinear N F → ℂ) = A.1 f := by
  subst τ
  exact ⟨A, hA, fun _ => rfl⟩

/-- In a square whose sides are regular normalized values, the image of the
first composite lies in the range of the last arrow of the second composite.
They have equal images if the first arrow of the second path is surjective, or
if the range of its last arrow is realized by an irreducible induced module. -/
def DiscreteSeriesReversalShuffleImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (R σ τ W : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    W * τ = σ * R →
    ∀ (A : InducedMap π s (permutedBlocks R π) (permutedParameter R s))
      (D : InducedMap (permutedBlocks R π) (permutedParameter R s)
        (permutedBlocks (B := permutedShape B R) σ (permutedBlocks R π))
        (permutedParameter (B := permutedShape B R) σ (permutedParameter R s)))
      (P : InducedMap π s (permutedBlocks τ π) (permutedParameter τ s))
      (Q : InducedMap (permutedBlocks τ π) (permutedParameter τ s)
        (permutedBlocks (B := permutedShape B τ) W (permutedBlocks τ π))
        (permutedParameter (B := permutedShape B τ) W (permutedParameter τ s))),
      IsNormalizedValue S a R π s A →
      IsNormalizedValue S a (B := permutedShape B R) σ (permutedBlocks R π)
        (permutedParameter R s) D →
      IsNormalizedValue S a τ π s P →
      IsNormalizedValue S a (B := permutedShape B τ) W (permutedBlocks τ π)
        (permutedParameter τ s) Q →
      IsNormalizedHolomorphicAt S a (σ * R) π s →
      let T := HarishChandraPair.coefficientIntertwinersComp A D
      inducedFunctionRange T ⊆ inducedFunctionRange Q ∧
      (Function.Surjective P.1 → inducedFunctionRange T = inducedFunctionRange Q) ∧
      ∀ (C : BlockShape N) (J : Blocks F C) (t : Fin C.length → ℂ)
        (E : InducedMap J t (permutedBlocks (σ * R) π) (permutedParameter (σ * R) s)),
        Function.Injective E.1 → inducedFunctionRange E = inducedFunctionRange Q →
        IsIrreducibleGKModule (inducedRep J t) (inducedLie J t) →
        inducedFunctionRange T = inducedFunctionRange Q

set_option maxHeartbeats 2600000 in
private theorem reversalShuffleImage_of_cocycle
    (hcoc : DiscreteSeriesNormalizedCocycleFor F S)
    (hnz : DiscreteSeriesNormalizedNonvanishingFor F S) :
    DiscreteSeriesReversalShuffleImageFor F S := by
  intro a N B π hπ R σ τ W s hperm A D P Q hA hD hP hQ hreg T
  obtain ⟨U, hU, hUs⟩ := hreg
  have hUval : IsNormalizedValue S a (σ * R) π s (U.value s) := ⟨U, hU, hUs, rfl⟩
  have hcomp := normalizedValue_compAt (hcoc a N B π hπ R σ) s hA hD hUval
  obtain ⟨U', hU', hpoint⟩ := value_of_equal_permutation hperm.symm hUval
  have hcomp' := normalizedValue_compAt (hcoc a N B π hπ τ W) s hP hQ hU'
  have hpoint' (f : inducedKFinite π s) :
      (T.1 f : Langlands.GeneralLinear N F → ℂ) = Q.1 (P.1 f) := by
    calc
      _ = ((U.value s).1 f : Langlands.GeneralLinear N F → ℂ) :=
        (congrArg Subtype.val (LinearMap.congr_fun hcomp f)).symm
      _ = (U'.1 f : Langlands.GeneralLinear N F → ℂ) := (hpoint f).symm
      _ = _ := congrArg Subtype.val (LinearMap.congr_fun hcomp' f)
  have hsub : inducedFunctionRange T ⊆ inducedFunctionRange Q := by
    rintro _ ⟨f, rfl⟩
    exact ⟨P.1 f, (hpoint' f).symm⟩
  refine ⟨hsub, fun hp => subset_antisymm hsub ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := hp y
    exact ⟨f, hpoint' f⟩
  intro C J t E hE he hJ
  have hTE : LinearMap.range T.1 ≤ LinearMap.range E.1 :=
    range_le_of_inducedFunctionRange_subset (he ▸ hsub)
  have hTnz : T.1 ≠ 0 := by
    intro hh
    apply hnz a N B π hπ (σ * R) s _ hUval
    apply Subtype.ext
    exact hcomp.trans hh
  obtain ⟨hEK, hEL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp E.2
  obtain ⟨hTK, hTL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp T.2
  obtain ⟨L, hL⟩ := exists_coefficientIntertwiner_lift
    (ρU := inducedRep π s) (πU := inducedLie π s)
    (ρV := inducedRep J t) (πV := inducedLie J t) E.1 hE T.1
    (fun f => hTE ⟨f, rfl⟩)
    (fun k u v huv => (hEK k v).trans
      ((congrArg (inducedRep (permutedBlocks (σ * R) π) (permutedParameter (σ * R) s) k) huv).trans
        (hTK k u).symm))
    (fun X u v huv => (hEL X v).trans
      ((congrArg (inducedLie (permutedBlocks (σ * R) π) (permutedParameter (σ * R) s) X) huv).trans
        (hTL X u).symm))
  obtain ⟨hLK, hLL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp L.2
  have hLonto : Function.Surjective L.1 := by
    have hstableK k (v : inducedKFinite J t) (hv : v ∈ LinearMap.range L.1) :
        inducedRep J t k v ∈ LinearMap.range L.1 := by
      obtain ⟨u, hu⟩ := hv
      exact ⟨_, (hLK k u).trans (congrArg (inducedRep J t k) hu)⟩
    have hstableL X (v : inducedKFinite J t) (hv : v ∈ LinearMap.range L.1) :
        inducedLie J t X v ∈ LinearMap.range L.1 := by
      obtain ⟨u, hu⟩ := hv
      exact ⟨_, (hLL X u).trans (congrArg (inducedLie J t X) hu)⟩
    rcases hJ.2 (LinearMap.range L.1) hstableK hstableL with hz | ht
    · have hLzero := LinearMap.range_eq_bot.mp hz
      exfalso
      apply hTnz
      apply LinearMap.ext
      intro f
      have hv := hL f
      rw [hLzero, LinearMap.zero_apply, map_zero] at hv
      exact hv.symm
    · exact LinearMap.range_eq_top.mp ht
  apply subset_antisymm hsub
  rw [← he]
  rintro _ ⟨v, rfl⟩
  obtain ⟨f, rfl⟩ := hLonto v
  exact ⟨f, congrArg Subtype.val (hL f).symm⟩

/-- The reversal-shuffle range comparison over both archimedean fields. -/
def DiscreteSeriesReversalShuffleImageStatement : Prop :=
  DiscreteSeriesReversalShuffleImageFor ℝ realParameterSystem ∧
    DiscreteSeriesReversalShuffleImageFor ℂ complexParameterSystem

theorem discreteSeriesReversalShuffleImage : DiscreteSeriesReversalShuffleImageStatement :=
  ⟨reversalShuffleImage_of_cocycle realDiscreteSeriesNormalizedCocycle
      discreteSeriesNormalizedNonvanishing.1,
    reversalShuffleImage_of_cocycle ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesNormalizedNonvanishing.2⟩

end Langlands.NormalizedIntertwining.Archimedean
