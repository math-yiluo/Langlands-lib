import Langlands.Representation.Aubert.General.SupportCategoryExactnessReduction
import Langlands.Representation.Classification.LinkedSegmentHeadKernel
import Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReductionProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueAlignment

/-!
# The reverse operator for the outer pair

At the pole in Mœglin–Waldspurger §I.6.2, the outer square-integrable blocks in
reverse order lie in the strict chamber. The kernel of the regular reverse value
is the induction of the heads of the union and optional intersection segments,
with the common twist of the residue.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Classification PadicField.TopologicalData QuotientImage
open Aubert.General.ExactnessDetection

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T).topology

private theorem complexTwistSegment_add
    (w w' : ℂ) (Δ : (T).Segment.{uV, uF}) :
    complexTwistSegment T w (complexTwistSegment T w' Δ) =
      complexTwistSegment T (w + w') Δ := by
  obtain ⟨ρ, m, hm⟩ := Δ
  exact congrArg (fun c => Segment.mk c m hm) (cuspidalComplexTwist_add T w w' ρ)

private theorem replacement_complexTwistSegment
    (w : ℂ) {L R U : (T).Segment.{uV, uF}} {I : Option ((T).Segment.{uV, uF})}
    (h : L.IsUnionIntersectionReplacement R U I) :
    (complexTwistSegment T w L).IsUnionIntersectionReplacement (complexTwistSegment T w R)
      (complexTwistSegment T w U) (I.map (complexTwistSegment T w)) := by
  have hinj := cuspidalCharacterTwist_injective.{uF, uV}
    (complexPowerCharacter T w) (isOpen_ker_complexPowerCharacter T w)
  obtain ⟨hu, hi⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [complexTwistSegment, support_segmentCharacterTwist, hu, Set.image_union]
  cases I with
  | none =>
    change L.support ∩ R.support = ∅ at hi
    change (complexTwistSegment T w L).support ∩ (complexTwistSegment T w R).support = ∅
    rw [complexTwistSegment, complexTwistSegment, support_segmentCharacterTwist,
      support_segmentCharacterTwist, ← Set.image_inter hinj, hi, Set.image_empty]
  | some J =>
    change J.support = L.support ∩ R.support at hi
    change (complexTwistSegment T w J).support =
      (complexTwistSegment T w L).support ∩ (complexTwistSegment T w R).support
    simp only [complexTwistSegment, support_segmentCharacterTwist, hi, Set.image_inter hinj]

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option maxHeartbeats 1600000 in
private theorem strictTwoBlockKernel {N : ℕ} (B : BlockShape N) (h₂ : B.length = 2)
    (σ : Equiv.Perm (Fin B.length)) (hσ : σ = Fin.revPerm)
    (π : Blocks.{uF, max uF uV} T B) (hπ : IsUnitarySquareIntegrableBlocks.{uF, uV} T π)
    (Δ : Fin B.length → (T).Segment.{max uF uV, uF})
    (hd : ∀ i, (Δ i).degree = B.size i)
    (hh : ∀ i, (T).IsSegmentHead (Δ i) ((hd i).symm ▸ π i))
    (t : Fin B.length → ℂ) (ht : StrictAnti fun i => (t i).re)
    (hp : (complexTwistSegment T (t ⟨1, by omega⟩) (Δ ⟨1, by omega⟩)).Precedes
      (complexTwistSegment T (t ⟨0, by omega⟩) (Δ ⟨0, by omega⟩)))
    (U : (T).Segment.{max uF uV, uF}) (I : Option ((T).Segment.{max uF uV, uF}))
    (hUI : Segment.IsUnionIntersectionReplacement
      (complexTwistSegment T (t ⟨0, by omega⟩) (Δ ⟨0, by omega⟩))
      (complexTwistSegment T (t ⟨1, by omega⟩) (Δ ⟨1, by omega⟩)) U I) :
    IsNormalizedHolomorphicAt F ψ ν σ π t ∧
      ∀ A, IsNormalizedValue F ψ ν σ π t A →
        ∀ e : (T).SegmentProductDatum.{max uF uV, uF} N,
          e.multisegment = (↑(U :: I.toList) : (T).Multisegment.{max uF uV, uF}) →
          e.HasSegmentHeads → Nonempty (A.ker.toRepresentation.Equiv e.induced.representation) := by
  subst σ
  rcases B with ⟨r, size, positive, sum_eq⟩
  change r = 2 at h₂
  subst r
  dsimp at Δ t hd hh
  have hsize : (fun i => (Δ i).degree) = size := funext hd
  subst hsize
  let d : (T).SegmentProductDatum.{max uF uV, uF} N :=
    { length := 2
      segments := fun i => complexTwistSegment T (t i) (Δ i)
      degree_sum := sum_eq
      blocks := twistedBlocks T ⟨2, fun i => (Δ i).degree, positive, sum_eq⟩ π t }
  have hh' : d.HasSegmentHeads := fun i =>
    isSegmentHead_complexTwistSegment T (Δ i) (π i) (hh i) (t i)
  have horder : d.IsPrecedenceOrdered := by
    change ∀ i j : Fin 2, i < j → ¬
      (complexTwistSegment T (t i) (Δ i)).Precedes (complexTwistSegment T (t j) (Δ j))
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact hp.not_reverse (cuspidalIntegralTwistFreeness.{uF, max uF uV} F T)
  obtain ⟨hhol, hhead⟩ := strictLanglandsQuotientImage.{uF, uV} p F ψ ν N _ π hπ t ht
  refine ⟨hhol, ?_⟩
  intro A hA e he heh
  let f := SmoothRep.ofHom A
  let q := SmoothRep.hom (imageProjection f)
  have hker : q.ker = A.ker := by
    apply Subrepresentation.ext
    exact LinearMap.ker_rangeRestrict A.toLinearMap
  have hE := linkedSegmentHeadKernel.{uF, uV} F T N d e rfl hp U I hUI he heh
    (SmoothRep.image f) ⟨horder, hh', hhead A hA⟩ q (imageProjection_surjective f)
  change Nonempty (q.ker.toRepresentation.Equiv e.induced.representation) at hE
  rw [hker] at hE
  exact hE

/-- The intersection segment for the outer pair, when its length is positive. -/
def spehDiscreteResidueOptionalIntersection
    (Δ Δ' : (T).Segment.{uV, uF}) (a : ℕ) : Option ((T).Segment.{uV, uF}) :=
  if hlt : a + 1 < min Δ.length Δ'.length then
    some (spehDiscreteResidueIntersection Δ Δ' a hlt)
  else none

set_option maxHeartbeats 1600000 in
/-- At the Speh–discrete pole the reverse swap of the outer pair is regular. For
any induction of the fully twisted replacement segment heads, its representation
is equivalent to the actual kernel of the reverse value. -/
theorem spehDiscretePairReverseOuterKernel {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (π : Blocks.{uF, max uF uV} T (Shahidi.twoBlocks n n' hn hn'))
    (hπ : IsUnitarySquareIntegrableBlocks.{uF, uV} T π)
    (Δ Δ' : (T).Segment.{max uF uV, uF}) (hΔ : Δ.degree = n) (hΔ' : Δ'.degree = n')
    (hh : (T).IsSegmentHead Δ (hΔ.symm ▸ π 0)) (hh' : (T).IsSegmentHead Δ' (hΔ'.symm ▸ π 1))
    (ρ : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (a : ℕ) (s : Fin 2 → ℂ) (hs : IsSpehDiscretePairPoint F Δ Δ' ρ ρ' (a + 1) s)
    (hle : a + 1 ≤ min Δ.length Δ'.length) :
    let c : ℂ := s 0 + ((a : ℂ) + 1) / 2
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let t := permutedParameter σ (![s 0 - ((a : ℂ) + 1) / 2, s 1] : Fin 2 → ℂ)
    let π' := permutedBlocks σ π
    IsNormalizedHolomorphicAt F ψ ν σ π' t ∧
      ∀ A, IsNormalizedValue F ψ ν σ π' t A →
        ∀ e : (T).SegmentProductDatum.{max uF uV, uF} (n + n'),
          e.multisegment =
            (↑(complexTwistSegment T c (spehDiscreteResidueUnion Δ Δ' a) ::
              ((spehDiscreteResidueOptionalIntersection F Δ Δ' a).map
                (complexTwistSegment T c)).toList) : (T).Multisegment.{max uF uV, uF}) →
          e.HasSegmentHeads → Nonempty (A.ker.toRepresentation.Equiv e.induced.representation) := by
  let c : ℂ := s 0 + ((a : ℂ) + 1) / 2
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let t : Fin 2 → ℂ := permutedParameter (B := Shahidi.twoBlocks n n' hn hn') σ
    (![s 0 - ((a : ℂ) + 1) / 2, s 1] : Fin 2 → ℂ)
  let π' := permutedBlocks σ π
  let D : Fin 2 → (T).Segment.{max uF uV, uF} := fun i => pairSegments T Δ Δ' (σ⁻¹ i)
  let L := complexTwistSegment T (-((a : ℂ) + 1)) Δ
  let R := spehDiscreteResidueOuterRight Δ' a s
  let U := spehDiscreteResidueUnion Δ Δ' a
  let I := spehDiscreteResidueOptionalIntersection F Δ Δ' a
  have hswap0 : σ⁻¹ 0 = 1 := by decide
  have hswap1 : σ⁻¹ 1 = 0 := by decide
  have ht0 : t 0 = s 1 := by
    unfold t permutedParameter
    rw [hswap0]
    rfl
  have ht1 : t 1 = s 0 - ((a : ℂ) + 1) / 2 := by
    unfold t permutedParameter
    rw [hswap1]
    rfl
  have ht : StrictAnti fun i => (t i).re := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    change (t 1).re < (t 0).re
    rw [ht1, ht0]
    have hRe := hs.2
    change (s 0).re + ((a + 1 : ℕ) : ℝ) / 2 +
      |((Δ.length : ℝ) - 1) / 2 - ((Δ'.length : ℝ) - 1) / 2| = (s 1).re at hRe
    push_cast at hRe
    have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
    have habs : 0 ≤ |((Δ.length : ℝ) - 1) / 2 - ((Δ'.length : ℝ) - 1) / 2| :=
      abs_nonneg _
    rw [Complex.sub_re]
    norm_num [Complex.add_re, Complex.div_re]
    linarith only [hRe, ha, habs]
  have hL : complexTwistSegment T c L = complexTwistSegment T (t 1) (D 1) := by
    rw [ht1, show D 1 = Δ by change pairSegments T Δ Δ' (σ⁻¹ 1) = Δ; rw [hswap1]; rfl]
    dsimp only [L, c]
    rw [complexTwistSegment_add]
    congr 1
    ring
  have hR : complexTwistSegment T c R = complexTwistSegment T (t 0) (D 0) := by
    rw [ht0, show D 0 = Δ' by change pairSegments T Δ Δ' (σ⁻¹ 0) = Δ'; rw [hswap0]; rfl]
    dsimp only [R, spehDiscreteResidueOuterRight]
    change complexTwistSegment T c (complexTwistSegment T (s 1 - c) Δ') = _
    rw [complexTwistSegment_add]
    congr 1
    ring
  obtain ⟨hp, hboundary, hoverlap⟩ :=
    spehDiscreteResidueOuterSegments F Δ Δ' ρ ρ' hρ hρ' a s hs hle
  have hpre : (complexTwistSegment T (t 1) (D 1)).Precedes
      (complexTwistSegment T (t 0) (D 0)) := by
    rw [← hL, ← hR]
    exact precedes_segmentCharacterTwist _ _ hp
  have hUI : L.IsUnionIntersectionReplacement R U I := by
    unfold I spehDiscreteResidueOptionalIntersection
    split
    · exact hoverlap _
    · exact hboundary (by omega)
  have hrep := (replacement_complexTwistSegment F c hUI).symm
  rw [hL, hR] at hrep
  have hswap : σ = (Fin.revPerm : Equiv.Perm (Fin 2)) := by decide
  let B' := permutedShape (Shahidi.twoBlocks n n' hn hn') σ
  have hd : ∀ i, (D i).degree = B'.size i :=
    fun i => pairSegments_degree T hn hn' Δ hΔ Δ' hΔ' (σ⁻¹ i)
  have hdHead : ∀ i, (T).IsSegmentHead (D i) ((hd i).symm ▸ π' i) :=
    fun i => pairSegments_isSegmentHead (hΔ := hΔ) (hΔ' := hΔ') hh hh' (σ⁻¹ i)
  exact strictTwoBlockKernel F ψ ν B' rfl σ hswap π' (fun i => hπ (σ⁻¹ i))
    D hd hdHead t ht hpre (complexTwistSegment T c U)
    (I.map (complexTwistSegment T c)) hrep

end Langlands.NormalizedIntertwining
