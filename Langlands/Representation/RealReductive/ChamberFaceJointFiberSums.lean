import Langlands.Analysis.LogarithmicCentralFibers
import Langlands.Representation.RealReductive.ChamberFaceJointCoordinates

/-! # Joint chamber fibers at strictly negative complementary coordinates -/

noncomputable section

open Set MvPolynomial
open scoped Classical
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

open CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u} [Fintype I] (S : Set P.simpleRestrictedRoots)

local notation "Δ" => P.simpleRestrictedRoots
local notation "Comp" => (Sᶜ : Set Δ)
local notation "K" => R.maximalCompact × R.maximalCompact
local notation "point[" k "," H "]" => ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G))

/-- The affine slice with complementary logarithmic coordinates fixed at `y`. -/
def chamberFaceJointSlice (L : P.splitPart ≃ₗ[ℝ] ((I ⊕ Δ) → ℝ))
    (x : (I ⊕ S) → ℝ) (y : Comp → ℝ) : P.splitPart :=
  P.chamberFaceJointDirection S L x + P.chamberFaceOffset S L y

set_option maxHeartbeats 800000 in
/-- On a strictly negative complementary slice, the active polynomial is a finite
central exponential polynomial whose coefficients are the joint chamber fibers. -/
theorem exists_chamberFaceJointFiberSums (hmin : P.IsMinimal)
    (e : Module.Basis I ℝ P.centralSplitRange) {E₀ : CoefficientExpansion P K} {f : G → ℂ}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    (y : Comp → ℝ) (hy : ∀ j, y j < 0) (k : K) {s : S → ℝ} (hs : ∀ i, s i ≤ 0)
    (B : Finset (I → ℂ))
    (hB : ∀ ν ∈ E₀.exponents,
      affineLogarithmicWeight (P.chamberFaceJointDirection S
        (P.chamberLogarithmicCoordinates hmin e)) ν ∘ Sum.inl ∈ B)
    (q : (S → ℂ) → (I → ℝ) → MvPolynomial S ℂ) (D : ℕ)
    (hD : ∀ η z, (q η z).totalDegree ≤ D)
    (hshift : ∀ z, HasLogarithmicExponentShiftCover {η | q η z ≠ 0})
    (hq : ∀ (z : I → ℝ) (x : S → ℝ), (∀ i, x i < s i) →
      (Summable fun η => ‖logarithmicPolynomialTerm (q η z) η x‖) ∧
      HasSum (fun η => logarithmicPolynomialTerm (q η z) η x)
        (f (point[k, P.chamberFaceSplitMap S (P.chamberLogarithmicCoordinates hmin e)
          (Sum.elim z y, x)]))) :
    let L := P.chamberLogarithmicCoordinates hmin e
    let A := P.chamberFaceJointDirection S L
    ∃ p : ((I ⊕ S) → ℂ) → MvPolynomial (I ⊕ S) ℂ,
      (∀ θ, (p θ).totalDegree ≤ E₀.degreeBound) ∧
      {θ | p θ ≠ 0} ⊆ affineLogarithmicWeight A '' E₀.exponents ∧
      (∀ θ x, HasSum (fun ν : {ν // affineLogarithmicWeight A ν = θ} =>
        E₀.term ν.val k (P.chamberFaceJointSlice S L x y))
        (logarithmicPolynomialTerm (p θ) θ x)) ∧
      ∀ η x, eval (realCoordinateInclusion (x ∘ Sum.inr)) (q η (x ∘ Sum.inl)) =
        ∑ c ∈ B, logarithmicPolynomialTerm (p (Sum.elim c η)) (Sum.elim c 0) x := by
  let L := P.chamberLogarithmicCoordinates hmin e
  let A := P.chamberFaceJointDirection S L
  let T := P.chamberFaceOffset S L y
  let r : (I ⊕ S) → ℝ := Sum.elim 0 s
  let F (x : (I ⊕ S) → ℝ) := f (point[k, A x + T])
  have hH (x : (I ⊕ S) → ℝ) (hx : ∀ i, x i < r i) : A x + T ∈ P.openPositiveChamber := by
    apply (P.mem_openPositiveChamber_iff_chamberLogarithmicCoordinates hmin e _).mpr
    intro j
    rw [show A x + T = P.chamberFaceSplitMap S L (Sum.elim (x ∘ Sum.inl) y, x ∘ Sum.inr) from
      P.chamberFaceJointDirection_add_offset S L x y]
    by_cases hj : j ∈ S
    · have he := P.chamberFaceSplitMap_coord S L (Sum.elim (x ∘ Sum.inl) y) (x ∘ Sum.inr)
        (Sum.inr ⟨j, hj⟩)
      change _ = x (Sum.inr ⟨j, hj⟩) at he
      exact he ▸ (hx (Sum.inr ⟨j, hj⟩)).trans_le (hs ⟨j, hj⟩)
    · have he := P.chamberFaceSplitMap_coord S L (Sum.elim (x ∘ Sum.inl) y) (x ∘ Sum.inr)
        (Sum.inl (Sum.inr ⟨j, hj⟩))
      change _ = y ⟨j, hj⟩ at he
      exact he ▸ hy ⟨j, hj⟩
  obtain ⟨p, hp, hsupport, hfiber, _⟩ := E₀.exists_regrouping_affineLogarithmicSlice A T k r F
    (fun x hx => hE₀ (A x + T) (hH x hx) k)
  refine ⟨p, hp, hsupport, hfiber, fun η x => ?_⟩
  let w := affineLogarithmicWeight A
  let wa := affineLogarithmicWeight (P.chamberFaceActiveDirection S L)
  have hw (ν : P.ComplexDual) : w ν ∘ Sum.inr = wa ν :=
    funext (P.chamberFaceJointWeight_inr S L ν)
  have hactive := P.hasSum_facePolynomialFiber S hmin e hE₀ hlead
    (Sum.elim (x ∘ Sum.inl) y) hy k hs (fun η => q η (x ∘ Sum.inl)) D
    (fun η => hD η _) (hshift _) (hq _) η (x ∘ Sum.inr)
  have hax : A x + T = P.chamberFaceSplitMap S L (Sum.elim (x ∘ Sum.inl) y, x ∘ Sum.inr) :=
    P.chamberFaceJointDirection_add_offset S L x y
  let E : {ν : P.ComplexDual // w ν ∘ Sum.inr = η} ≃ {ν // wa ν = η} :=
    { toFun := fun ν => ⟨ν.val, (hw ν.val).symm.trans ν.property⟩
      invFun := fun ν => ⟨ν.val, (hw ν.val).trans ν.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hactive' : HasSum (fun ν : {ν // w ν ∘ Sum.inr = η} => E₀.term ν.val k (A x + T))
      (logarithmicPolynomialTerm (q η (x ∘ Sum.inl)) η (x ∘ Sum.inr)) := by
    change HasSum ((fun ν : {ν // wa ν = η} => E₀.term ν.val k (A x + T)) ∘ E) _
    apply E.hasSum_iff.mpr
    rw [hax]
    exact hactive
  have hz (ν : P.ComplexDual) (hν : w ν ∘ Sum.inl ∉ B) : E₀.term ν k (A x + T) = 0 := by
    have hc : E₀.coefficient ν k (A x + T) = 0 := by
      by_contra hc
      exact hν (hB ν ⟨k, A x + T, hc⟩)
    rw [term, hc, zero_mul]
  have he := eq_sum_jointFrequencyFiber w B (fun ν => E₀.term ν k (A x + T)) hz η _
    (fun θ => logarithmicPolynomialTerm (p θ) θ x) hactive' (fun θ => hfiber θ x)
  have hsum : (∑ c ∈ B, logarithmicPolynomialTerm (p (Sum.elim c η)) (Sum.elim c η) x) =
      (∑ c ∈ B, logarithmicPolynomialTerm (p (Sum.elim c η)) (Sum.elim c 0) x) *
        Complex.exp (logarithmicExponentEvaluation η (x ∘ Sum.inr)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => logarithmicPolynomialTerm_sumElim _ c η x
  rw [hsum] at he
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) he

end Langlands.RealReductive.ParabolicPair
