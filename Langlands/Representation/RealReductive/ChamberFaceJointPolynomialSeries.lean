import Langlands.Analysis.LogarithmicJointReconstruction
import Langlands.Representation.RealReductive.ChamberFaceJointFiberSums
import Langlands.Representation.RealReductive.ChamberFacePolynomialSeries

/-! # Joint logarithmic series on the closed complementary chamber -/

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
  {I E : Type u} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set P.simpleRestrictedRoots)

local notation "Δ" => P.simpleRestrictedRoots
local notation "Comp" => (Sᶜ : Set Δ)
local notation "Axes" => I ⊕ Δ
local notation "Joint" => I ⊕ S
local notation "K" => R.maximalCompact × R.maximalCompact
local notation "point[" k "," H "]" => ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G))

variable (hmin : P.IsMinimal) (e : Module.Basis I ℝ P.centralSplitRange)

local notation "L" => P.chamberLogarithmicCoordinates hmin e
local notation "A" => P.chamberFaceJointDirection S L
local notation "params[" z "," y "]" => Sum.elim (realCoordinateInclusion z) (realCoordinateInclusion y)

/-- Real complementary parameters in the face tube at zero central coordinates. -/
def chamberFaceRealComplementaryDomain (a : Axes → ℝ) (δ : ℝ) : Set (Comp → ℝ) :=
  {y | Sum.elim (0 : I → ℂ) (realCoordinateInclusion y) ∈ P.chamberFaceParameterDomain S a δ}

private theorem inter_nonpositive_subset_closure_inter_negative {κ : Type*}
    {W : Set (κ → ℝ)} (hW : IsOpen W) :
    W ∩ {y | ∀ i, y i ≤ 0} ⊆ closure (W ∩ {y | ∀ i, y i < 0}) := by
  rintro y ⟨hy, hle⟩
  have hypi : y ∈ closure (Set.pi univ (fun _ : κ => Iio (0 : ℝ))) := by
    rw [mem_closure_pi]
    intro i _
    rw [closure_Iio]
    exact hle i
  apply mem_closure_iff.mpr
  intro O hO hyo
  obtain ⟨z, ⟨hzo, hzw⟩, hzp⟩ := mem_closure_iff.mp hypi (O ∩ W) (hO.inter hW) ⟨hyo, hy⟩
  exact ⟨z, hzo, hzw, fun i => hzp i (mem_univ _)⟩

set_option maxHeartbeats 900000 in
/-- An active face series with holomorphic parameter coefficients gives joint
polynomials at all real nonpositive complementary parameters in its tube. The
polynomials recover the exact joint chamber fibers at strictly negative parameters. -/
theorem exists_chamberFaceJointPolynomialSeriesWithBounds
    {E₀ : CoefficientExpansion P K} {f : G → ℂ}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    {a : Axes → ℝ} {δ : ℝ} {s : S → ℝ} (hs : ∀ i, s i ≤ 0)
    {F : P.chamberFaceGermTube S a δ → E} {ℓ : K → E →L[ℂ] ℂ}
    {𝒦 : Set (Set (I ⊕ Comp → ℂ))}
    (hF : P.HasChamberFacePolynomialSeriesOn S F s ℓ 𝒦) (k : K)
    (hagree : ∀ H : P.splitPart, ∀ h : realCoordinateInclusion (L H) ∈ P.chamberFaceGermTube S a δ,
      ℓ k (F ⟨_, h⟩) = f (point[k, H])) :
    let W := P.chamberFaceRealComplementaryDomain S a δ
    ∃ (r : S → ℝ) (p : (Joint → ℂ) → (Comp → ℝ) → MvPolynomial Joint ℂ),
      (∀ i, r i ≤ s i) ∧ (∀ θ y, (p θ y).totalDegree ≤ E₀.degreeBound) ∧
      (∀ y ∈ W, (∀ j, y j ≤ 0) → {θ | p θ y ≠ 0} ⊆ affineLogarithmicWeight A '' E₀.exponents) ∧
      (∀ y ∈ W, (∀ j, y j < 0) → ∀ θ x,
        HasSum (fun ν : {ν // affineLogarithmicWeight A ν = θ} =>
          E₀.term ν.val k (A x + P.chamberFaceOffset S L y))
          (logarithmicPolynomialTerm (p θ y) θ x)) ∧
      (∀ y ∈ W, (∀ j, y j ≤ 0) → ∀ x, (∀ i, x (Sum.inr i) < r i) →
        Summable (fun θ => ‖logarithmicPolynomialTerm (p θ y) θ x‖) ∧
        HasSum (fun θ => logarithmicPolynomialTerm (p θ y) θ x)
          (f (point[k, A x + P.chamberFaceOffset S L y]))) ∧
      ((∀ C ⊆ P.chamberFaceParameterDomain S a δ, IsCompact C → C ∈ 𝒦) →
        HasNormalLogarithmicPolynomialBounds (W ∩ {y | ∀ j, y j ≤ 0}) r p) := by
  obtain ⟨q, D, hD, hshift, hcont, hsum, hmaj⟩ := hF
  let W := P.chamberFaceRealComplementaryDomain S a δ
  let U := W ∩ {y | ∀ j, y j < 0}
  let V := W ∩ {y | ∀ j, y j ≤ 0}
  have hc (z : I → ℝ) : Continuous (fun y : Comp → ℝ => params[z, y]) := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl i => exact continuous_const
    | inr j => exact (continuous_apply j).comp realCoordinateInclusion.continuous
  have hW : IsOpen W := (P.isOpen_chamberFaceParameterDomain S a δ).preimage (hc 0)
  have hpar (y : Comp → ℝ) (hy : y ∈ W) (z : I → ℝ) :
      params[z, y] ∈ P.chamberFaceParameterDomain S a δ := by
    intro j
    exact hy j
  let Q (η : S → ℂ) (z : I → ℝ) (y : Comp → ℝ) := q η k params[z, y]
  let g (x : Joint → ℝ) (y : Comp → ℝ) := f (point[k, A x + P.chamberFaceOffset S L y])
  have hreal (y : Comp → ℝ) (hy : y ∈ W) (z : I → ℝ) (x : S → ℝ) (hx : ∀ i, x i < s i) :
      Summable (fun η => ‖logarithmicPolynomialTerm (Q η z y) η x‖) ∧
      HasSum (fun η => logarithmicPolynomialTerm (Q η z y) η x)
        (f (point[k, P.chamberFaceSplitMap S L (Sum.elim z y, x)])) := by
    have hw : realCoordinateInclusion x ∈ logarithmicDomain s := by
      intro i
      simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using hx i
    obtain ⟨h, hsum'⟩ := hsum params[z, y] (hpar y hy z) _ hw k
    let H := P.chamberFaceSplitMap S L (Sum.elim z y, x)
    have hp : realCoordinateInclusion (L H) =
        (P.chamberFaceLogarithmicSplit S).symm (params[z, y], realCoordinateInclusion x) := by
      rw [P.chamberFaceSplitMap_realCoordinateInclusion]
      congr 2
      funext i
      cases i <;> rfl
    have he := hagree H (hp.symm ▸ h)
    rw [show (⟨realCoordinateInclusion (L H), hp.symm ▸ h⟩ : P.chamberFaceGermTube S a δ) =
        ⟨_, h⟩ from Subtype.ext hp] at he
    exact ⟨hsum'.1, he ▸ hsum'.2⟩
  obtain ⟨B, hB⟩ := P.exists_chamberFaceCentralFrequencies S hmin e hlead
  choose p₀ hpD hpS hpFiber hpRep using fun y : U =>
    P.exists_chamberFaceJointFiberSums S hmin e hE₀ hlead y.val y.property.2 k hs B hB
      (fun η z => Q η z y.val) D (fun η z => hD η k _)
      (fun z => hshift.mono (fun η hη => ⟨k, params[z, y.val], hη⟩)) (hreal y.val y.property.1)
  let F₀ (η : S → ℂ) (x : Joint → ℝ) (y : Comp → ℝ) :=
    eval (realCoordinateInclusion (x ∘ Sum.inr)) (Q η (x ∘ Sum.inl) y)
  have hF₀ (η : S → ℂ) (x : Joint → ℝ) : ContinuousOn (F₀ η x) V :=
    ((hcont η k (realCoordinateInclusion (x ∘ Sum.inr))).continuousOn.comp (hc _).continuousOn
      (fun y hy => hpar y hy.1 _))
  have hcover : HasLogarithmicExponentShiftCover {η | ∃ x y, F₀ η x y ≠ 0} := by
    apply hshift.mono
    rintro η ⟨x, y, hη⟩
    refine ⟨k, params[x ∘ Sum.inl, y], fun h => ?_⟩
    exact hη (by simp [F₀, Q, h])
  have hab (y : Comp → ℝ) (hy : y ∈ V) (x : Joint → ℝ) (hx : ∀ i, x (Sum.inr i) < s i) :
      Summable (fun η => ‖F₀ η x y * Complex.exp (logarithmicExponentEvaluation η (x ∘ Sum.inr))‖) ∧
      HasSum (fun η => F₀ η x y * Complex.exp (logarithmicExponentEvaluation η (x ∘ Sum.inr)))
        (g x y) := by
    change _ ∧ HasSum _ (f (point[k, A x + P.chamberFaceOffset S L y]))
    rw [P.chamberFaceJointDirection_add_offset]
    exact hreal y hy.1 (x ∘ Sum.inl) (x ∘ Sum.inr) hx
  have hBQ (θ : Joint → ℂ) (hθ : θ ∈ affineLogarithmicWeight A '' E₀.exponents) :
      θ ∘ Sum.inl ∈ B := by
    obtain ⟨ν, hν, rfl⟩ := hθ
    exact hB ν hν
  obtain ⟨r, p, hr, hpdeg, hpsupp, hp₀, hpp, hnormal⟩ := exists_logarithmicJointReconstructionWithBounds
    B E₀.degreeBound _ hBQ (show U ⊆ V from fun _ h => ⟨h.1, fun i => (h.2 i).le⟩)
    (inter_nonpositive_subset_closure_inter_negative hW) F₀ s g hF₀ hcover hab p₀ hpD hpS hpRep
  refine ⟨r, p, hr, hpdeg, fun y hy hn => hpsupp y ⟨hy, hn⟩, ?_, (fun y hy hn => hpp y ⟨hy, hn⟩), ?_⟩
  swap
  · intro hsets
    apply hnormal
    intro C hC hcompact x hx
    let z := x ∘ Sum.inl
    let w := realCoordinateInclusion (x ∘ Sum.inr)
    have hw : w ∈ logarithmicDomain s := by
      intro i
      simpa only [w, realCoordinateInclusion_apply, Function.comp_apply, Complex.ofReal_re] using hx i
    have hmem : (fun y => params[z, y]) '' C ∈ 𝒦 :=
      hsets _ (image_subset_iff.mpr fun y hy => hpar y (hC hy).1 z) (hcompact.image (hc z))
    obtain ⟨b, hb, hbound⟩ := hmaj _ hmem w hw k
    exact ⟨b, hb, fun η y hy => hbound η _ (mem_image_of_mem _ hy)⟩
  intro y hy hn θ x
  rw [hp₀ ⟨y, hy, hn⟩ θ]
  exact hpFiber ⟨y, hy, hn⟩ θ x

set_option maxHeartbeats 900000 in
/-- An active face series with holomorphic parameter coefficients gives joint
polynomials at all real nonpositive complementary parameters in its tube. The
polynomials recover the exact joint chamber fibers at strictly negative parameters. -/
theorem exists_chamberFaceJointPolynomialSeries
    {E₀ : CoefficientExpansion P K} {f : G → ℂ}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    {a : Axes → ℝ} {δ : ℝ} {s : S → ℝ} (hs : ∀ i, s i ≤ 0)
    {F : P.chamberFaceGermTube S a δ → E} {ℓ : K → E →L[ℂ] ℂ}
    (hF : P.HasChamberFacePolynomialSeries S F s ℓ) (k : K)
    (hagree : ∀ H : P.splitPart, ∀ h : realCoordinateInclusion (L H) ∈ P.chamberFaceGermTube S a δ,
      ℓ k (F ⟨_, h⟩) = f (point[k, H])) :
    let W := P.chamberFaceRealComplementaryDomain S a δ
    ∃ (r : S → ℝ) (p : (Joint → ℂ) → (Comp → ℝ) → MvPolynomial Joint ℂ),
      (∀ i, r i ≤ s i) ∧ (∀ θ y, (p θ y).totalDegree ≤ E₀.degreeBound) ∧
      (∀ y ∈ W, (∀ j, y j ≤ 0) → {θ | p θ y ≠ 0} ⊆ affineLogarithmicWeight A '' E₀.exponents) ∧
      (∀ y ∈ W, (∀ j, y j < 0) → ∀ θ x,
        HasSum (fun ν : {ν // affineLogarithmicWeight A ν = θ} =>
          E₀.term ν.val k (A x + P.chamberFaceOffset S L y))
          (logarithmicPolynomialTerm (p θ y) θ x)) ∧
      ∀ y ∈ W, (∀ j, y j ≤ 0) → ∀ x, (∀ i, x (Sum.inr i) < r i) →
        Summable (fun θ => ‖logarithmicPolynomialTerm (p θ y) θ x‖) ∧
        HasSum (fun θ => logarithmicPolynomialTerm (p θ y) θ x)
          (f (point[k, A x + P.chamberFaceOffset S L y])) := by
  obtain ⟨q, D, hD, hshift, hcont, hsum⟩ := hF
  have h : P.HasChamberFacePolynomialSeriesOn S F s ℓ ∅ :=
    ⟨q, D, hD, hshift, hcont, hsum, fun _ h => False.elim h⟩
  obtain ⟨r, p, hr, hp, hs, he, hsum, _⟩ :=
    P.exists_chamberFaceJointPolynomialSeriesWithBounds S hmin e hE₀ hlead hs h k hagree
  exact ⟨r, p, hr, hp, hs, he, hsum⟩

end Langlands.RealReductive.ParabolicPair
