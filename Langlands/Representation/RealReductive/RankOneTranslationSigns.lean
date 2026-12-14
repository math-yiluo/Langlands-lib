import Langlands.Representation.RealReductive.RankOneSplitCoroot
import Langlands.Representation.RealReductive.WeakCoinvariantTranslation
import Langlands.Representation.RealReductive.CompactCorootTransport
import Langlands.Representation.RealReductive.CompactCartanWallShift
import Langlands.Representation.RealReductive.CompactCartanTranslationCentralAction
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence

/-! # Signs of translated compact Cartan parameters in split rank at most one -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.Archimedean LieModule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G} {t : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (t →ₗ[ℝ] ℂ)} {lam mu : t →ₗ[ℝ] ℂ}

local notation "K" => R.complexCartanSubalgebra t

/-- The parameter character of the complexified form equals the compact Cartan character. -/
theorem highestWeightParameterCharacter_complexCartanForm (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hK : IsSplitCartan K) (ν : t →ₗ[ℝ] ℂ) :
    highestWeightParameterCharacter hK (R.complexCartanForm ν) =
      R.compactCartanCentralCharacter ht hΔ ν :=
  (R.cartanSliceParameterCharacter_eq_complex ht.1 ν).symm.trans
    (R.cartanSliceParameterCharacter_compact ht hΔ ν)

/-- Two dominant parameters evaluated on a common real multiple of a coroot
have real parts with nonnegative product, also after a common Weyl action. -/
theorem nonneg_mul_re_of_dominant (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hK : IsSplitCartan K) {ν μ : t →ₗ[ℝ] ℂ}
    (hd : R.IsDominant t Δ ν) (hd' : R.IsDominant t Δ μ)
    (hi : ∀ X, (ν X).re = 0) (hi' : ∀ X, (μ X).re = 0)
    (s : rootReflectionGroup K) {α : K →ₗ[ℂ] ℂ} {h : K} (ha : IsNormalizedCoroot α h) (r : ℝ) :
    0 ≤ (s.val (R.complexCartanForm ν) ((r : ℂ) • h)).re *
      (s.val (R.complexCartanForm μ) ((r : ℂ) • h)).re := by
  obtain ⟨b, hb, he⟩ := (R.isCompactCorootTransport_complexCartanForm ht).weyl hK s α h ha
  have hp : 0 ≤ R.rootPairing t ν b * R.rootPairing t μ b := by
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ hb with h | h
    · exact mul_nonneg (hd b h) (hd' b h)
    · apply mul_nonneg_of_nonpos_of_nonpos
      · simpa only [R.rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.neg_apply,
          Complex.neg_im, neg_nonneg] using hd _ h
      · simpa only [R.rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.neg_apply,
          Complex.neg_im, neg_nonneg] using hd' _ h
  rw [map_smul, map_smul, he ν, he μ, R.compactCartanForm_corootElement ht hb hi,
    R.compactCartanForm_corootElement ht hb hi', smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
    R.compactCartanCorootEvaluation_apply, R.compactCartanCorootEvaluation_apply,
    ← mul_assoc r (2 / R.rootPairing t b b), ← mul_assoc r (2 / R.rootPairing t b b), mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) hp

namespace FiniteDimensionalCartanTraceData

variable {F : HilbertRepresentation.{v,w} G} [FiniteDimensional ℂ F.Space]
  (D : R.FiniteDimensionalCartanTraceData t F Δ (-mu))

local notation "ι" => Fin (Module.finrank ℂ F.Space)
local notation "e" => R.finiteDimensionalHarishChandraEquiv F
local notation "dF" => harishChandraLieAction R F.toFrechet

/-- Weights of the finite factor on the complexification of the compact Cartan. -/
def complexWeight (i : ι) : K →ₗ[ℂ] ℂ := R.complexCartanForm (D.weight i)

theorem weight_complex (i : ι) (Y : K) :
    dF Y ((e).symm (D.basis i)) = D.complexWeight i Y • (e).symm (D.basis i) :=
  mem_lieHomWeightSpace.mp
    (R.compactCartanWeightSpace_eq_lieHomWeightSpace dF (D.weight i) ▸ D.mem_weight i) Y

/-- If subtracting a weight from the target reaches the source orbit,
the two parameters arise by applying one Weyl element to the original pair. -/
theorem exists_common_weyl (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hK : IsSplitCartan K) (hi : ∀ X, (lam X).re = 0) (hd : R.IsDominant t Δ lam)
    (i : ι) (hc : highestWeightParameterCharacter hK (R.complexCartanForm lam - D.complexWeight i) =
      R.compactCartanCentralCharacter ht hΔ (lam + mu)) :
    ∃ s : rootReflectionGroup K, s.val (R.complexCartanForm lam) = R.complexCartanForm lam ∧
      s.val (R.complexCartanForm (lam + mu)) = R.complexCartanForm lam - D.complexWeight i := by
  have hchar := highestWeightParameterCharacter_complexCartanForm ht hΔ hK
  rw [← hchar, highestWeightParameterCharacter_eq_iff] at hc
  obtain ⟨s, hs⟩ := hc
  obtain ⟨p, hp⟩ := exists_perm_weightBasis (D.basis.map (e).symm) D.complexWeight
    (d := dF) D.weight_complex hK s
  have he : R.complexCartanForm (D.tensorParameter lam (p i)) = s.val (R.complexCartanForm lam) := by
    have heq : R.complexCartanForm (D.tensorParameter lam (p i)) =
        R.complexCartanForm (lam + mu) + D.complexWeight (p i) := by
      apply R.complexCartan_ext
      intro X
      rw [LinearMap.add_apply, complexWeight, R.complexCartanForm_one,
        R.complexCartanForm_one, R.complexCartanForm_one]
      rfl
    rw [heq, ← hs, hp, map_sub, sub_add_cancel]
  have hj : p i = D.lowest := by
    apply D.eq_lowest_of_tensorCentralCharacter_eq ht hΔ hi hd
    rw [← hchar, ← hchar, he]
    exact ((highestWeightParameterCharacter_eq_iff hK _ _).mpr ⟨s, rfl⟩).symm
  rw [hj, D.tensorParameter_lowest] at he
  refine ⟨s⁻¹, ?_, ?_⟩
  · exact s.val.symm_apply_eq.mpr he
  · exact s.val.symm_apply_eq.mpr hs.symm

theorem hasTranslationSignComparison (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hK : IsSplitCartan K) (hi : ∀ X, (lam X).re = 0) (hd : R.IsDominant t Δ lam)
    (hi' : ∀ X, ((lam + mu) X).re = 0) (hd' : R.IsDominant t Δ (lam + mu))
    {P : ParabolicPair R} {H : LieSubalgebra ℂ R.complexLieAlgebra} (hc : P.HasSplitCorootLines H) :
    GKModule.HasTranslationSignComparison P H K hK D.complexWeight (R.complexCartanForm lam)
      (R.compactCartanCentralCharacter ht hΔ (lam + mu)) := by
  intro a _ ha g hm Z hz i hχ hpos
  obtain ⟨α, h, r, hα, rfl⟩ := hc.image ha g hm Z hz
  obtain ⟨s, hs, hs'⟩ := D.exists_common_weyl ht hΔ hK hi hd i hχ
  have hprod := nonneg_mul_re_of_dominant ht hΔ hK hd' hd hi' hi s hα r
  rw [hs', hs] at hprod
  exact nonneg_of_mul_nonneg_right hprod hpos

universe s
variable (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
  (hr : R.HasSplitRankAtMostOne) (hI : R.IsInnerType)
  (hi : ∀ X, (lam X).re = 0) (hd : R.IsDominant t Δ lam)
  (hi' : ∀ X, ((lam + mu) X).re = 0) (hd' : R.IsDominant t Δ (lam + mu))
  (X : GKModule.{u,v,s} R) (hadm : X.IsAdmissible) (hfg : X.IsFinitelyGenerated)
  (hs : X.HasStrictCoinvariants)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction
    (R.compactCartanCentralCharacter ht hΔ (lam + mu)))

local notation "E" => hilbertGKModule R F
local notation "χ" => R.compactCartanCentralCharacter ht hΔ lam
local notation "M" => X.translation E χ hI

include D hr hi hd hi' hd' hadm hfg hs hX in
/-- Strict inequalities for the source module imply weak inequalities on
every minimal parabolic quotient of the translation with scalar centre. -/
theorem hasWeakCoinvariantsAt (hM : HasSpecifiedInfinitesimalCharacter R (M).lieAction χ)
    (P : ParabolicPair R) (hp : P.IsMinimal) : (M).HasWeakCoinvariantsAt P := by
  have : FiniteDimensional ℂ (E).Space :=
    FiniteDimensional.of_injective (e).toLinearMap (e).injective
  obtain ⟨H, hc⟩ := P.exists_hasSplitCorootLines hr ht
  have hK : IsSplitCartan K := R.isSplitCartan_complexified splitCartanOfReductive t ht.1
  exact GKModule.hasWeakCoinvariantsAt_translation hI P hp X hadm hfg E hK
    (D.basis.map (e).symm) D.complexWeight D.weight_complex (R.complexCartanForm lam)
    _ hX hs χ hc.cartan ⟨_, hc.regular⟩ rfl
    (highestWeightParameterCharacter_complexCartanForm ht hΔ hK lam) hM
    (D.hasTranslationSignComparison ht hΔ hK hi hd hi' hd' hc)

include D hr hi hd hi' hd' hadm hfg hs hX in
/-- An irreducible translation to the closed chamber has an invariant
positive form under the strict source inequalities and the lowest weight conditions. -/
theorem isUnitarizable_translation (h₀ : R.zeroGroup = ⊤)
    (hF : R.HasPositiveRootShiftWeights Δ (-mu) (E).lieAction)
    {f : (E).Space} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace (E).lieAction (-mu) = ℂ ∙ f)
    (hirr : (M).IsIrreducible) :
    R.harishChandraPair.IsUnitarizable (M).compactAction (M).lieAction := by
  have : FiniteDimensional ℂ (E).Space :=
    FiniteDimensional.of_injective (e).toLinearMap (e).injective
  have hM : HasSpecifiedInfinitesimalCharacter R (M).lieAction χ :=
    R.hasSpecifiedInfinitesimalCharacter_compactCartanTranslation ht hΔ hi hd
      X.lieAction (E).lieAction hX hF hf hline
  have hadmU : (X.tensor E).IsAdmissible := isAdmissibleGKModule_tensor hadm (E).compatible.2.1
  have hadmM : (M).IsAdmissible := isAdmissibleGKModule_generalizedEigenspace R χ hI
    (X.tensor E).compatible hadmU
  obtain ⟨P, hp⟩ := exists_minimalParabolicPair R
  exact (M).isUnitarizable_of_weakCoinvariantsAt P hI h₀ hirr hadmM hp
    (D.hasWeakCoinvariantsAt ht hΔ hr hI hi hd hi' hd' X hadm hfg hs hX hM P hp)

end FiniteDimensionalCartanTraceData
end Langlands.RealReductive.RealReductiveGroup
