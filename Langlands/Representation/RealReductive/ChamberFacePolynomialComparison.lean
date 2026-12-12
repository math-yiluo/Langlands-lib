import Langlands.Representation.RealReductive.ChamberFaceLogarithmicCoordinates
import Langlands.Representation.RealReductive.ChamberLogarithmicSystem
import Langlands.Representation.RealReductive.CoefficientLogarithmicSlices

/-! # Comparison of the chamber and active face coefficients -/

noncomputable section

open Set MvPolynomial
open scoped Classical
open Langlands.Analysis

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u} [Fintype I]

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => I ⊕ Δ

variable (S : Set P.simpleRestrictedRoots)

local notation "Params" => I ⊕ (Sᶜ : Set Δ)

/-- Convert real face parameters and active logarithmic coordinates to a split point. -/
def chamberFaceSplitMap (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ)) :
    ((Params → ℝ) × (S → ℝ)) ≃ₗ[ℝ] P.splitPart :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (P.chamberFaceLogarithmicIndex S)).trans
    (LinearEquiv.sumArrowLequivProdArrow Params S ℝ ℝ)).symm.trans L.symm

omit [Fintype I] in
theorem chamberFaceSplitMap_coord (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (p : Params → ℝ) (x : S → ℝ) (i : Params ⊕ S) :
    L (P.chamberFaceSplitMap S L (p, x)) (P.chamberFaceLogarithmicIndex (I := I) S i) =
      Sum.elim p x i := by
  let e := LinearEquiv.funCongrLeft ℝ ℝ (P.chamberFaceLogarithmicIndex (I := I) S)
  have h := e.apply_symm_apply (Sum.elim p x)
  change e (L (L.symm (e.symm (Sum.elim p x)))) i = _
  rw [LinearEquiv.apply_symm_apply, h]

theorem chamberFaceSplitMap_realCoordinateInclusion (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (p : Params → ℝ) (x : S → ℝ) :
    realCoordinateInclusion (L (P.chamberFaceSplitMap S L (p, x))) =
      (P.chamberFaceLogarithmicSplit S).symm (realCoordinateInclusion p, realCoordinateInclusion x) := by
  apply (P.chamberFaceLogarithmicSplit S).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · cases i with
    | inl i =>
      simp only [chamberFaceLogarithmicSplit_fst_inl, realCoordinateInclusion_apply]
      exact_mod_cast P.chamberFaceSplitMap_coord S L p x (Sum.inl (Sum.inl i))
    | inr j =>
      simp only [chamberFaceLogarithmicSplit_fst_inr, realCoordinateInclusion_apply]
      exact_mod_cast P.chamberFaceSplitMap_coord S L p x (Sum.inl (Sum.inr j))
  · simp only [chamberFaceLogarithmicSplit_snd, realCoordinateInclusion_apply]
    exact_mod_cast P.chamberFaceSplitMap_coord S L p x (Sum.inr j)

/-- The direction map of a face slice at fixed real parameters. -/
def chamberFaceActiveDirection (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ)) :
    (S → ℝ) →ₗ[ℝ] P.splitPart :=
  (P.chamberFaceSplitMap S L).toLinearMap.comp (LinearMap.inr ℝ _ _)

omit [Fintype I] in
theorem chamberFaceActiveDirection_add (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (p : Params → ℝ) (x : S → ℝ) :
    P.chamberFaceActiveDirection S L x + P.chamberFaceSplitMap S L (p, 0) =
      P.chamberFaceSplitMap S L (p, x) := by
  change P.chamberFaceSplitMap S L (0, x) + P.chamberFaceSplitMap S L (p, 0) = _
  rw [← map_add]
  simp

local notation "K" => R.maximalCompact × R.maximalCompact
local notation "weight[" L "]" => CoefficientExpansion.affineLogarithmicWeight (P.chamberFaceActiveDirection S L)

/-- On the active directions, subtraction of a positive-root sum becomes addition
of a nonnegative integer tuple. -/
theorem hasLogarithmicExponentShiftCover_chamberFace (hmin : P.IsMinimal)
    (e : Module.Basis I ℝ P.centralSplitRange) {E₀ : CoefficientExpansion P K}
    (hlead : E₀.HasFiniteLeadingExponents) :
    HasLogarithmicExponentShiftCover
      (weight[P.chamberLogarithmicCoordinates hmin e] '' E₀.exponents) := by
  let L := P.chamberLogarithmicCoordinates hmin e
  let B (i : S) := P.chamberFaceActiveDirection S L (Pi.basisFun ℝ S i)
  have hsimple (i : S) (j : Δ) :
      (j : Module.Dual ℝ P.splitPart) (B i) = if j = i.val then -1 else 0 := by
    rw [← neg_neg ((j : Module.Dual ℝ P.splitPart) (B i)),
      ← P.chamberLogarithmicCoordinates_inr hmin e]
    change -(L (B i) (Sum.inr j)) = _
    by_cases hj : j ∈ S
    · have hc := P.chamberFaceSplitMap_coord S L 0 (Pi.basisFun ℝ S i) (Sum.inr ⟨j, hj⟩)
      change L (B i) (Sum.inr j) = Pi.basisFun ℝ S i ⟨j, hj⟩ at hc
      rw [hc, Pi.basisFun_apply, Pi.single_apply]
      by_cases hi : j = i.val <;> simp [Subtype.ext_iff, eq_comm, hi]
    · have hc := P.chamberFaceSplitMap_coord S L 0 (Pi.basisFun ℝ S i)
        (Sum.inl (Sum.inr ⟨j, hj⟩))
      change L (B i) (Sum.inr j) = 0 at hc
      rw [hc, ite_eq_right (by rintro rfl; exact hj i.property), neg_zero]
  have hshift (α : Module.Dual ℝ P.splitPart) (hα : α ∈ AddSubmonoid.closure P.positiveRoots) :
      ∃ n : S → ℕ, ∀ i, -(α (B i)) = (n i : ℝ) := by
    induction hα using AddSubmonoid.closure_induction with
    | mem α hα =>
      refine ⟨fun i => P.simpleRootMultiplicity ⟨α, hα⟩ i.val, fun i => ?_⟩
      have h := DFunLike.congr_fun (P.sum_simpleRootMultiplicity ⟨α, hα⟩) (B i)
      simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
        smul_eq_mul] at h
      change α (B i) = _ at h
      rw [h]
      simp [hsimple]
    | zero => exact ⟨0, fun i => by simp⟩
    | add α β _ _ hα hβ =>
      obtain ⟨m, hm⟩ := hα
      obtain ⟨n, hn⟩ := hβ
      refine ⟨m + n, fun i => ?_⟩
      change -(α (B i) + β (B i)) = ((m i + n i : ℕ) : ℝ)
      push_cast
      linarith [hm i, hn i]
  refine ⟨(hlead.1.image (weight[L])).toFinset, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨μ, hμ, α, hα, rfl⟩ := hlead.2 ν hν
  obtain ⟨n, hn⟩ := hshift α hα
  refine ⟨weight[L] μ, (hlead.1.image (weight[L])).mem_toFinset.mpr ⟨μ, hμ, rfl⟩, n,
    funext fun i => ?_⟩
  change μ (B i) - (α (B i) : ℂ) - (P.rho (B i) : ℂ) =
    μ (B i) - (P.rho (B i) : ℂ) + (n i : ℂ)
  rw [← Complex.ofReal_natCast, ← hn i, Complex.ofReal_neg]
  ring

local notation "slice[" L "," p "," x "]" => P.chamberFaceSplitMap S L (p, x)
local notation "point[" k "," H "]" => ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G))

/-- A polynomial series agreeing with the chamber expansion on a face slice has the
chamber fiber sums as its terms at every real active coordinate on that slice. -/
theorem hasSum_facePolynomialFiber (hmin : P.IsMinimal)
    (e : Module.Basis I ℝ P.centralSplitRange) {E₀ : CoefficientExpansion P K} {f : G → ℂ}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    (p : Params → ℝ) (hneg : ∀ j : (Sᶜ : Set Δ), p (Sum.inr j) < 0) (k : K)
    {s : S → ℝ} (hs : ∀ i, s i ≤ 0)
    (q : (S → ℂ) → MvPolynomial S ℂ) (D : ℕ) (hD : ∀ η, (q η).totalDegree ≤ D)
    (hshift : HasLogarithmicExponentShiftCover {η | q η ≠ 0})
    (hq : ∀ x : S → ℝ, (∀ i, x i < s i) →
      (Summable fun η => ‖logarithmicPolynomialTerm (q η) η x‖) ∧
      HasSum (fun η => logarithmicPolynomialTerm (q η) η x)
        (f (point[k, slice[P.chamberLogarithmicCoordinates hmin e, p, x]]))) :
    ∀ η x, HasSum (fun ν : {ν // weight[P.chamberLogarithmicCoordinates hmin e] ν = η} =>
      E₀.term ν.val k (slice[P.chamberLogarithmicCoordinates hmin e, p, x]))
      (logarithmicPolynomialTerm (q η) η x) := by
  let L := P.chamberLogarithmicCoordinates hmin e
  have hcover := P.hasLogarithmicExponentShiftCover_chamberFace S hmin e hlead
  let H (x : S → ℝ) := P.chamberFaceSplitMap S L (p, x)
  let f₀ (x : S → ℝ) := f ((k.1 : G) * (P.splitPartExp (H x) : G) * (k.2 : G))
  have hH (x : S → ℝ) (hx : ∀ i, x i < s i) : H x ∈ P.openPositiveChamber := by
    apply (P.mem_openPositiveChamber_iff_chamberLogarithmicCoordinates hmin e (H x)).mpr
    intro j
    by_cases hj : j ∈ S
    · have he := P.chamberFaceSplitMap_coord S L p x (Sum.inr ⟨j, hj⟩)
      change L (H x) (Sum.inr j) = x ⟨j, hj⟩ at he
      exact he ▸ (hx ⟨j, hj⟩).trans_le (hs _)
    · have he := P.chamberFaceSplitMap_coord S L p x (Sum.inl (Sum.inr ⟨j, hj⟩))
      change L (H x) (Sum.inr j) = p (Sum.inr ⟨j, hj⟩) at he
      exact he ▸ hneg ⟨j, hj⟩
  obtain ⟨q₀, hD₀, hshift₀, hfiber, hq₀⟩ := E₀.exists_regrouping_affineLogarithmicSlice
    (P.chamberFaceActiveDirection S L) (P.chamberFaceSplitMap S L (p, 0)) k s f₀
    (fun x hx => by
      rw [P.chamberFaceActiveDirection_add]
      exact hE₀ (H x) (hH x hx) k)
  have heq : q₀ = q := eq_of_hasSum_logarithmicPolynomial_eq q₀ q E₀.degreeBound D s
    (hcover.mono hshift₀) hshift hD₀ hD hq₀ hq
  intro η x
  simpa only [heq, P.chamberFaceActiveDirection_add] using hfiber η x

end Langlands.RealReductive.ParabolicPair
