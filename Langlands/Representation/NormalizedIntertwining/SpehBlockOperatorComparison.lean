import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockCommonChamber
import Langlands.Representation.NormalizedIntertwining.SpehBlockNormalization
import Langlands.Representation.NormalizedIntertwining.SpehBlockRestrictedDescent
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof

/-! The analytic comparison for the permutation of whole Speh blocks. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF uV

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {n k : Fin m → ℕ} {σ : Equiv.Perm (Fin m)}
  {w' : Equiv.Perm (Fin (∑ i, (k i + 1)))}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Compare the normalized restriction in the segment diagram with the
coarse standard intertwiner, once the two integral realizations commute. -/
theorem normalizedHolomorphicAt_of_centeredSegmentIntegralSquare
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} T (segmentBlockShape n k))
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i)) :
    let B₀ := segmentBlockShape n k
    let B₁ := permutedShape B₀ σ
    let J₁ := permutedBlocks («T» := T) (B := B₀) σ J
    let S₀ := segmentShape n k
    let S₁ := permutedShape S₀ w'⁻¹
    let S₂ := permutedShape S₁ w'
    let w := segmentReversal k
    let C := permutedShape S₂ w
    let τ := segmentBlockPermutation n k σ
    let C₁ := permutedShape C τ
    let ξ := permutedBlocks («T» := T) (B := S₂) w
      (permutedBlocks («T» := T) (B := S₁) w' (permutedBlocks («T» := T) (B := S₀)
        w'⁻¹ (segmentBlocks T k δ)))
    let ξ₁ := permutedBlocks («T» := T) (B := C) τ ξ
    let u : (Fin m → ℂ) → Fin C.length → ℂ := fun t =>
      permutedParameter (B := S₂) w
        (permutedParameter (B := S₁) w' (permutedParameter (B := S₀) w'⁻¹ (segmentParameter k t)))
    let u₁ : (Fin m → ℂ) → Fin C₁.length → ℂ := fun t => permutedParameter (B := C) τ (u t)
    let v₁ : (Fin m → ℂ) → Fin B₁.length → ℂ := permutedParameter (B := B₀) σ
    ∀ (E : ∀ t, InducedMap T B₀ J t (B' := C) ξ (u t))
      (D : ∀ t, InducedMap T B₁ J₁ (v₁ t) (B' := C₁) ξ₁ (u₁ t))
      (Dchart : CompactChart T B₁ J₁ →ₗ[ℂ] CompactChart T C₁ ξ₁),
      (∀ t, Function.Injective (D t)) →
      (∀ t (v : induced T B₁ J₁ (v₁ t)),
        compactRestriction (π := ξ₁) (s := u₁ t) (D t v) =
          Dchart (compactRestriction (π := J₁) (s := v₁ t) v)) →
      (letI := F.canonicalTopologicalData.topology
       letI : MeasurableSpace F.Carrier := borel F.Carrier
       ∀ t (A : InducedMap T B₀ J t (B' := B₁) J₁ (v₁ t))
         (A' : InducedMap T C ξ (u t) (B' := C₁) ξ₁ (u₁ t)),
         IsIntertwiningIntegral («T» := T) (B := B₀) ν.val.measure σ J t A →
         IsIntertwiningIntegral («T» := T) (B := C) ν.val.measure τ ξ (u t) A' →
         (D t).comp A = A'.comp (E t)) →
      ∀ (P : RationalFamily («T» := T) (B := C) (B' := C₁) ξ ξ₁ u u₁),
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := C) τ ξ) u P →
      ∀ (Q : RationalFamily («T» := T) (B := B₀) (B' := C₁) J ξ₁ id u₁),
      (∀ t (f : induced T B₀ J t) g,
        P.denAt t • inducedEval (π := ξ₁) (s := u₁ t) (Q.num t f) g =
          Q.denAt t • inducedEval (π := ξ₁) (s := u₁ t) (P.num t (E t f)) g) →
      ∀ {s : Fin m → ℂ}, Q.IsRegularAt s → Q.value s ≠ 0 →
    IsNormalizedHolomorphicAt F ψ ν σ J s ∧
      ∀ A, IsNormalizedValue F ψ ν σ J s A → A ≠ 0 := by
  intro B₀ B₁ J₁ S₀ S₁ S₂ w C τ C₁ ξ ξ₁ u u₁ v₁ E D Dchart hD hDchart hM P hP Q hQ s hs hQs
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hJ' (i : Fin m) : Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible := by
    have hirr := (hJ i).2.1.1
    exact ⟨hirr, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F T
      (J i).representation (J i).isSmooth hirr⟩
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof p F ψ ν _ B₀ J hJ' σ
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence p F ψ ν _ B₀ J hJ' σ
  obtain ⟨R, ⟨Lf, ef, R₀, hLf, hR₀, hR⟩, hRP⟩ := hP
  have hcoarse : ∃ a : ℝ, ∀ t ∈ convergenceChamber σ a,
      P₀.IsRegularAt t ∧ IsIntertwiningIntegral («T» := T) (B := B₀) ν.val.measure σ J t
        (P₀.value t) := hP₀
  have hfine : ∃ b : ℝ, ∀ v ∈ convergenceChamber τ b,
      R₀.IsRegularAt v ∧ IsIntertwiningIntegral («T» := T) (B := C) ν.val.measure τ ξ v
        (R₀.value v) := hR₀
  obtain ⟨a, ha⟩ := hcoarse
  obtain ⟨b, hb⟩ := hfine
  obtain ⟨c, hc⟩ := exists_convergenceChamber_segmentBlockPermutation n k σ w' a (max (-1) b)
  refine normalizedHolomorphicAt_of_restrictedIntertwiningComparison
    (F := F) (ψ := ψ) (ν := ν) (B := B₀) (C := C) (σ := σ) (τ := τ) (π := J) (ρ := ξ) (u := u)
    (P₀ := P₀) (R := R) (R₀ := R₀) (P := P) Q (L := L) (e := e) (Lf := Lf) (ef := ef)
    hL hP₀ hR hRP E D hQ Dchart hD hDchart
    (W := convergenceChamber σ c) (isOpen_convergenceChamber _ _) (convergenceChamber_nonempty _ _)
    ?_ hs hQs
  intro t ht
  obtain ⟨hcta, hctb⟩ := hc t ht
  obtain ⟨hP₀t, hA⟩ := ha t hcta
  obtain ⟨hR₀t, hAf⟩ := hb (u t) fun ij hij => (le_max_right (-1) b).trans_lt (hctb ij hij)
  obtain ⟨hn, hd, hnz⟩ :=
    normalizingFactors_eq_for_centeredSegments n k σ F δ ψ ν hImage J hJ w' t L e Lf ef hL hLf
  exact ⟨hP₀t, hR₀t, hnz (fun ij hij => (le_max_left (-1) b).trans_lt (hctb ij hij)), hn, hd,
    hM t (P₀.value t) (R₀.value (u t)) hA hAf⟩

end Langlands.NormalizedIntertwining
