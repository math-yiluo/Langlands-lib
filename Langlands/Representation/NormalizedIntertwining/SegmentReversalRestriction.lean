import Langlands.Representation.NormalizedIntertwining.SegmentReversalContinuation
import Langlands.Representation.NormalizedIntertwining.SegmentReversalImage

/-! The quotient and inclusion describe every regular value of the restricted reversal. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Set

universe uF uV

namespace RationalFamily

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {B C : BlockShape N}
  {π : Blocks.{uF, uV} T B} {ρ : Blocks.{uF, uV} T C}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {η : (ι → ℂ) → Fin C.length → ℂ}
  {r : (κ → ℂ) → ι → ℂ}

set_option maxHeartbeats 600000 in
/-- A fixed compact-chart map that gives the original values on the pulled-back
regular locus gives every regular value of the restricted family. -/
theorem value_eq_fixedChart_of_isRestrictionOf (P : RationalFamily π ρ θ η)
    (L : RationalFamily π ρ (fun t => θ (r t)) (fun t => η (r t)))
    (hL : IsRestrictionOf r P L)
    (A : ∀ t, InducedMap T B π (θ (r t)) ρ (η (r t)))
    (a : CompactChart T B π →ₗ[ℂ] CompactChart T C ρ)
    (ha : ∀ t f, compactRestriction (A t f) = a (compactRestriction f))
    (hA : ∀ t, P.IsRegularAt (r t) → P.value (r t) = A t)
    {s : κ → ℂ} (hs : L.IsRegularAt s) : L.value s = A s := by
  have hn : L.num s = L.denAt s • A s := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply compactRestriction_injective (B := C) (π := ρ) (η (r s))
    let c := compactRestriction (B := B) (π := π) (s := θ (r s)) f
    let diff (t : κ → ℂ) := L.chartNumerator (parameterPoint T t) c - L.denAt t • a c
    have hdiff : IsEntireFamily diff :=
      (L.isEntireFamily_chartNumerator c).sub
        ((IsEntireFamily.const (a c)).smul (isEntire_regularEval T L.den))
    let U : Set (κ → ℂ) := {t | P.IsRegularAt (r t)}
    have hU : IsOpen U := (isEntire_regularEval T P.den).isOpen_ne_zero.preimage hL.1
    have hne : U.Nonempty := hL.2.1.nonempty
    have hzero (t : κ → ℂ) (ht : t ∈ U) : diff t = 0 := by
      let x : induced T B π (θ (r t)) :=
        extendParameter (B := B) (π := π) (s := θ (r s)) f (θ (r t))
      have hx : compactRestriction (B := B) (π := π) (s := θ (r t)) x = c :=
        compactRestriction_extendParameter (B := B) (π := π) (s := θ (r s)) f (θ (r t))
      have h := (num_eq_smul_value_of_isRestrictionOf hL ht).trans (congrArg (L.denAt t • ·) (hA t ht))
      refine sub_eq_zero.mpr ?_
      calc
        L.chartNumerator (parameterPoint T t) c = compactRestriction (L.num t x) :=
          ((L.chart t x).trans (congrArg (L.chartNumerator (parameterPoint T t)) hx)).symm
        _ = compactRestriction (L.denAt t • A t x) :=
          congrArg (compactRestriction (B := C) (π := ρ) (s := η (r t)))
            (DFunLike.congr_fun h x)
        _ = L.denAt t • a c :=
          (map_smul (compactRestriction (B := C) (π := ρ) (s := η (r t))) _ _).trans
            (congrArg (L.denAt t • ·) ((ha t x).trans (congrArg a hx)))
    have he := sub_eq_zero.mp (hdiff.eq_zero_of_eqOn_open hU hne hzero s)
    exact (L.chart s f).trans (he.trans
      ((congrArg (L.denAt s • ·) (ha s f).symm).trans
        (map_smul (compactRestriction (B := C) (π := ρ) (s := η (r s))) _ _).symm))
  rw [value, hn, smul_smul, inv_mul_cancel₀ hs, one_smul]

end RationalFamily

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T₀" => F.canonicalTopologicalData
local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T₀ k π
local notation "D₀" => segmentLocalBlocks T₀ n k π
local notation "B₁" => permutedShape B₀ w
local notation "ρ₁" => permutedBlocks (T := T₀) (B := B₀) w ρ₀

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1700000 in
/-- With the local offsets fixed, the normalized reversal on the space of
segment centers factors through the product of the specified local images. -/
theorem exists_segmentReversal_restricted_factorization
    (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
    (a : ∀ i, Fin (k i + 1) → ℂ) (Q : SegmentLocalReversalPresentations.{uF, uV} k n π)
    (hQ : ∀ i, IsNormalizedPresentation.{uF, uV} F ψ ν (B := S₀ i)
      Fin.revPerm (segmentLocalBlocks.{uF, uV} T₀ n k π i) (Q i))
    (hq : ∀ i, (Q i).IsRegularAt (a i))
    (J : Blocks.{uF, max uF uV} T₀ C₀)
    (hJ : ∀ i, letI := F.canonicalTopologicalData.topology
      Nonempty (((Q i).value (a i)).range.toRepresentation.Equiv (J i).representation)) :
    let s (t : Fin m → ℂ) := segmentParametersWithOffsets k a t
    let r (t : Fin m → ℂ) := permutedParameter (B := B₀) w (s t)
    ∃ (D : ∀ t, InducedMap T₀ B₀ ρ₀ (s t) J t)
      (E : ∀ t, InducedMap T₀ C₀ J t (B' := B₁) ρ₁ (r t))
      (d : CompactChart T₀ B₀ ρ₀ →ₗ[ℂ] CompactChart T₀ C₀ J)
      (e : CompactChart T₀ C₀ J →ₗ[ℂ] CompactChart T₀ B₁ ρ₁),
      (∀ t, Function.Surjective (D t)) ∧ (∀ t, Function.Injective (E t)) ∧
      (∀ t f, compactRestriction (B := C₀) (π := J) (s := t) (D t f) =
        d (compactRestriction (B := B₀) (π := ρ₀) (s := s t) f)) ∧
      (∀ t f, compactRestriction (B := B₁) (π := ρ₁) (s := r t) (E t f) =
        e (compactRestriction (B := C₀) (π := J) (s := t) f)) ∧
      ∀ (L : RationalFamily (B := B₀) (B' := B₁) ρ₀ ρ₁ s r),
        IsRestrictedPresentation (IsNormalizedPresentation.{uF, uV} F ψ ν (B := B₀) w ρ₀) s L →
          ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t) := by
  let A : SegmentLocalReversal.{uF, uV} T₀ n k π a := fun i => (Q i).value (a i)
  obtain ⟨D, E, d, e, hD, hE, hd, he, hcomp⟩ :=
    exists_segmentReversal_factorization.{uF, uV} T₀ n k π a A J hJ
  refine ⟨D, E, d, e, hD, hE, hd, he, ?_⟩
  intro L hL t hLt
  obtain ⟨P, hP, hRes⟩ := hL
  have hc (v) (hv) :
      P.value (segmentParametersWithOffsets k a v) = (E v).comp (D v) :=
    (segmentReversal_value_eq.{uF, uV} (ψ := ψ) (ν := ν) (n := n) (k := k) (π := π)
      (t := v) (hπ := hπ) (P := P) (Q := Q) (hP := hP) (hQ := hQ) a hv hq).trans (hcomp v)
  exact P.value_eq_fixedChart_of_isRestrictionOf L hRes (fun v => (E v).comp (D v)) (e.comp d)
    (fun v f => (he v (D v f)).trans (congrArg e (hd v f))) hc hLt

end Langlands.NormalizedIntertwining
