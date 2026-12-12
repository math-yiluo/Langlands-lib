import Langlands.Representation.Archimedean.CoverParabolicFactorization
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Langlands.Representation.RealReductive.InductionCompactPairing

/-! # The compact Hermitian pairing on a finite central cover -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Topology
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (P : ParabolicPair R) (p : E →* G) (hp : IsFiniteCentralCover p)

variable [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  (κ : Measure (R.coverMaximalCompact p)) [κ.IsHaarMeasure] [IsProbabilityMeasure κ]

local notation "K" => R.coverMaximalCompact p
local notation "S" => P.coverContractingParabolic p

set_option maxHeartbeats 650000 in
include hp in
/-- The probability Haar average of a continuous right-modular scalar function over the
lifted compact is invariant under left translation. The function descends through the cover. -/
theorem integral_coverCompact_mul_left_of_inducing (hR : R.IsInnerType) {f : E → ℂ}
    (hf : Continuous f)
    (hcov : ∀ (s : S) (y : E), f (y * s) =
      (Real.exp (2 * P.rho (P.coverParabolicSplitCoordinate p s⁻¹)) : ℂ) * f y)
    (g : E) :
    ∫ k : K, f (g * k) ∂κ = ∫ k : K, f k ∂κ := by
  let : T2Space G := R.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hfiber {x y : E} (h : p x = p y) : f x = f y := by
    have hxy : p (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    let s : S := ⟨x⁻¹ * y, by change p (x⁻¹ * y) ∈ P.inducingSubgroup; rw [hxy]; exact one_mem _⟩
    have hs : P.coverParabolicSplitCoordinate p s⁻¹ = 0 := by
      have he : (⟨p ((s⁻¹ : S) : E), (s⁻¹).property⟩ : P.inducingSubgroup) = 1 := by
        apply Subtype.ext
        change p ((x⁻¹ * y)⁻¹) = 1
        rw [map_inv, hxy, inv_one]
      rw [coverParabolicSplitCoordinate, he, map_one, P.splitCoord_of_mem (by simp)]
    have he := hcov s x
    rw [hs, map_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at he
    change f (x * (x⁻¹ * y)) = f x at he
    simpa only [mul_inv_cancel_left] using he.symm
  obtain ⟨lift, hlift⟩ := hp.surjective.hasRightInverse
  let F : G → ℂ := f ∘ lift
  have hF (y : E) : F (p y) = f y := hfiber (hlift (p y))
  have hq : IsQuotientMap (p : E → G) :=
    hp.isLocalHomeomorph.isOpenMap.isQuotientMap hp.isLocalHomeomorph.continuous hp.surjective
  have hFc : Continuous F := hq.continuous_iff.mpr (hf.congr fun y => (hF y).symm)
  have hFcove (s : P.inducingSubgroup) (y : G) :
      F (y * s) = (Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s⁻¹))) : ℂ) * F y := by
    obtain ⟨a, ha⟩ := hp.surjective (s : G)
    let b : S := ⟨a, show p a ∈ P.inducingSubgroup from ha.symm ▸ s.property⟩
    have hb : (⟨p ((b⁻¹ : S) : E), (b⁻¹).property⟩ : P.inducingSubgroup) = s⁻¹ := by
      apply Subtype.ext
      change p a⁻¹ = (s : G)⁻¹
      rw [map_inv, ha]
    have he := hcov b (lift y)
    rw [coverParabolicSplitCoordinate, hb, ← hF, ← hF, map_mul, hlift] at he
    simpa only [show p (b : E) = (s : G) from ha] using he
  let q : K →* R.maximalCompact :=
    { toFun := fun k => ⟨p k.val, k.property⟩
      map_one' := Subtype.ext (map_one p)
      map_mul' := fun k l => Subtype.ext (map_mul p k.val l.val) }
  have hqc : Continuous q := (hp.isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  have hqs : Surjective q := by
    intro k
    obtain ⟨l, hl⟩ := hp.surjective (k : G)
    exact ⟨⟨l, show p l ∈ R.maximalCompact from hl.symm ▸ k.property⟩, Subtype.ext hl⟩
  let : (κ.map q).IsHaarMeasure := Measure.isHaarMeasure_map κ q hqc hqs
    (isProperMap_iff_tendsto_cocompact.mp hqc.isProperMap).2
  let : IsProbabilityMeasure (κ.map q) :=
    (Measure.isProbabilityMeasure_map_iff hqc.measurable.aemeasurable).2 inferInstance
  have hmeas : κ.map q = R.maximalCompactHaar := isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hInt (x : E) :
      (∫ k : K, f (x * k) ∂κ) = ∫ k : R.maximalCompact, F (p x * k) ∂R.maximalCompactHaar := by
    have hFx : Continuous fun k : R.maximalCompact => F (p x * (k : G)) :=
      hFc.comp (continuous_const.mul continuous_subtype_val)
    rw [← hmeas, integral_map hqc.measurable.aemeasurable hFx.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
      change f (x * k) = F (p x * p k.val)
      rw [← map_mul, hF])
  calc
    _ = _ := hInt g
    _ = _ := P.integral_compact_mul_left_of_inducing hR hFc hFcove (p g)
    _ = _ := by simpa only [map_one, one_mul] using (hInt 1).symm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The Hermitian pairing on compact restrictions, linear in the second variable. -/
def coverCompactHermitianPairing (F J : E → W) : ℂ :=
  ∫ k : K, ⟪F k, J k⟫_ℂ ∂κ

set_option maxHeartbeats 650000 in
include hp in
/-- Normalized induction at `ξ` and at `-conj ξ` has an invariant compact
Hermitian pairing for the same unitary inducing representation. -/
theorem coverCompactHermitianPairing_translate (hR : R.IsInnerType)
    (σ : P.coverM p →* (W →L[ℂ] W)) (hσ : ∀ m x y, ⟪σ m x, σ m y⟫_ℂ = ⟪x, y⟫_ℂ)
    (ξ : P.ComplexDual) (F : P.inducedSmooth p σ ξ)
    (J : P.inducedSmooth p σ (P.hermitianDualExponent ξ))
    (hF : Continuous F.val) (hJ : Continuous J.val) (g : E) :
    coverCompactHermitianPairing p κ (fun y => F.val (g * y)) (fun y => J.val (g * y)) =
      coverCompactHermitianPairing p κ F.val J.val := by
  apply P.integral_coverCompact_mul_left_of_inducing p hp κ hR (hF.inner hJ) _ g
  intro s y
  obtain ⟨m, n, he⟩ := P.exists_coverMAN p hp s
  let H := P.coverParabolicSplitCoordinate p s
  have ha (x : E) : x * (s : E) = x * (m : E) * P.coverA p H * (n : E) := by
    rw [he]
    simp only [H, mul_assoc]
  have hsplit : P.coverParabolicSplitCoordinate p s⁻¹ = -H := by
    change P.splitCoord (P.inducingLevi (⟨p ((s⁻¹ : S) : E), (s⁻¹).property⟩ : P.inducingSubgroup)) = -H
    have he' : (⟨p ((s⁻¹ : S) : E), (s⁻¹).property⟩ : P.inducingSubgroup) =
        (⟨p (s : E), s.property⟩ : P.inducingSubgroup)⁻¹ := Subtype.ext (map_inv p (s : E))
    rw [he', map_inv, P.splitCoord_inv]
    rfl
  simp only [ha, F.property.2, J.property.2, inner_smul_left, inner_smul_right,
    hσ, ← Complex.exp_conj, map_neg, map_add, Complex.conj_ofReal, hermitianDualExponent_apply]
  rw [← mul_assoc, ← Complex.exp_add, hsplit, map_neg, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

end Langlands.RealReductive.ParabolicPair
