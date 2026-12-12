import Langlands.Representation.RealReductive.ChamberFacePolynomialComparison

/-! # Joint central and active coordinates at a standard face -/

noncomputable section

open Set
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

local notation "Comp" => (Sᶜ : Set Δ)
local notation "K" => R.maximalCompact × R.maximalCompact

/-- In the split component, vary the central and active coordinates and set
the complementary simple-root coordinates to zero. -/
def chamberFaceJointDirection (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ)) :
    ((I ⊕ S) → ℝ) →ₗ[ℝ] P.splitPart := by
  let embed : ((I ⊕ S) → ℝ) →ₗ[ℝ] ((I ⊕ Comp → ℝ) × (S → ℝ)) :=
    { toFun := fun x => (Sum.elim (x ∘ Sum.inl) 0, x ∘ Sum.inr)
      map_add' := fun x y => Prod.ext (funext fun i => by cases i <;> simp) rfl
      map_smul' := fun t x => Prod.ext (funext fun i => by cases i <;> simp) (funext fun _ => rfl) }
  exact (P.chamberFaceSplitMap S L).toLinearMap.comp embed

/-- The point with given complementary logarithmic coordinates and zero
central and active coordinates. -/
def chamberFaceOffset (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ)) (y : Comp → ℝ) : P.splitPart :=
  P.chamberFaceSplitMap S L (Sum.elim 0 y, 0)

omit [Fintype I] in
theorem chamberFaceJointDirection_add_offset (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (x : (I ⊕ S) → ℝ) (y : Comp → ℝ) :
    P.chamberFaceJointDirection S L x + P.chamberFaceOffset S L y =
      P.chamberFaceSplitMap S L (Sum.elim (x ∘ Sum.inl) y, x ∘ Sum.inr) := by
  change P.chamberFaceSplitMap S L (Sum.elim (x ∘ Sum.inl) 0, x ∘ Sum.inr) +
    P.chamberFaceSplitMap S L (Sum.elim 0 y, 0) = _
  rw [← map_add]
  congr 1
  exact Prod.ext (funext fun i => by cases i <;> simp) (add_zero _)

omit [Fintype I] in
theorem chamberFaceJointDirection_coord_compl (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (x : (I ⊕ S) → ℝ) (j : Comp) :
    L (P.chamberFaceJointDirection S L x) (Sum.inr j.val) = 0 :=
  P.chamberFaceSplitMap_coord S L (Sum.elim (x ∘ Sum.inl) 0) (x ∘ Sum.inr)
    (Sum.inl (Sum.inr j))

omit [Fintype I] in
theorem chamberFaceJointDirection_coord_active (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (x : (I ⊕ S) → ℝ) (j : S) :
    L (P.chamberFaceJointDirection S L x) (Sum.inr j.val) = x (Sum.inr j) :=
  P.chamberFaceSplitMap_coord S L (Sum.elim (x ∘ Sum.inl) 0) (x ∘ Sum.inr) (Sum.inr j)

omit [Fintype I] in
theorem chamberFaceJointDirection_coord_central (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (x : (I ⊕ S) → ℝ) (i : I) :
    L (P.chamberFaceJointDirection S L x) (Sum.inl i) = x (Sum.inl i) :=
  P.chamberFaceSplitMap_coord S L (Sum.elim (x ∘ Sum.inl) 0) (x ∘ Sum.inr)
    (Sum.inl (Sum.inl i))

open CoefficientExpansion

theorem chamberFaceJointWeight_inr (L : P.splitPart ≃ₗ[ℝ] (Axes → ℝ))
    (ν : P.ComplexDual) (i : S) :
    affineLogarithmicWeight (P.chamberFaceJointDirection S L) ν (Sum.inr i) =
      affineLogarithmicWeight (P.chamberFaceActiveDirection S L) ν i := by
  have he : P.chamberFaceJointDirection S L (Pi.basisFun ℝ (I ⊕ S) (Sum.inr i)) =
      P.chamberFaceActiveDirection S L (Pi.basisFun ℝ S i) := by
    change P.chamberFaceSplitMap S L
      (Sum.elim (Pi.basisFun ℝ (I ⊕ S) (Sum.inr i) ∘ Sum.inl) 0,
          Pi.basisFun ℝ (I ⊕ S) (Sum.inr i) ∘ Sum.inr) =
      P.chamberFaceSplitMap S L (0, Pi.basisFun ℝ S i)
    congr 1
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · cases j <;> simp [Pi.basisFun_apply]
    · simp [Pi.basisFun_apply, Pi.single_apply]
  simp only [affineLogarithmicWeight, he]

theorem chamberFaceJointDirection_basis_inl_mem_centralSplitRange (hmin : P.IsMinimal)
    (e : Module.Basis I ℝ P.centralSplitRange) (i : I) :
    P.chamberFaceJointDirection S (P.chamberLogarithmicCoordinates hmin e)
      (Pi.basisFun ℝ (I ⊕ S) (Sum.inl i)) ∈ P.centralSplitRange := by
  apply P.mem_centralSplitRange_iff_simpleRestrictedRoots.mpr
  intro j
  let L := P.chamberLogarithmicCoordinates hmin e
  let x := Pi.basisFun ℝ (I ⊕ S) (Sum.inl i)
  have h : L (P.chamberFaceJointDirection S L x) (Sum.inr j) = 0 := by
    by_cases hj : j ∈ S
    · rw [P.chamberFaceJointDirection_coord_active S L x ⟨j, hj⟩]
      simp [x, Pi.basisFun_apply]
    · exact P.chamberFaceJointDirection_coord_compl S L x ⟨j, hj⟩
  change P.chamberLogarithmicCoordinates hmin e _ _ = _ at h
  simpa only [P.chamberLogarithmicCoordinates_inr, neg_eq_zero] using h

private theorem rootShift_apply_of_mem_centralSplitRange {H : P.splitPart}
    (hH : H ∈ P.centralSplitRange) {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ AddSubmonoid.closure P.positiveRoots) : α H = 0 := by
  induction hα using AddSubmonoid.closure_induction with
  | mem β hβ =>
    obtain ⟨X, rfl⟩ := hH
    exact IsRoot.apply_centralSplitInclusion P hβ.1 X
  | zero => rfl
  | add β γ _ _ hβ hγ => change β H + γ H = 0; rw [hβ, hγ, zero_add]

/-- The chamber exponents have finitely many central frequencies because
positive-root shifts vanish on the central split component. -/
theorem exists_chamberFaceCentralFrequencies (hmin : P.IsMinimal)
    (e : Module.Basis I ℝ P.centralSplitRange) {E₀ : CoefficientExpansion P K}
    (hlead : E₀.HasFiniteLeadingExponents) :
    ∃ B : Finset (I → ℂ), ∀ ν ∈ E₀.exponents,
      (affineLogarithmicWeight (P.chamberFaceJointDirection S
        (P.chamberLogarithmicCoordinates hmin e)) ν ∘ Sum.inl) ∈ B := by
  let L := P.chamberLogarithmicCoordinates hmin e
  let A := P.chamberFaceJointDirection S L
  let wt (ν : P.ComplexDual) := affineLogarithmicWeight A ν ∘ Sum.inl
  let hB := hlead.1.image wt
  refine ⟨hB.toFinset, fun ν hν => hB.mem_toFinset.mpr ?_⟩
  obtain ⟨μ, hμ, α, hα, rfl⟩ := hlead.2 ν hν
  refine ⟨μ, hμ, funext fun i => ?_⟩
  let H := A (Pi.basisFun ℝ (I ⊕ S) (Sum.inl i))
  have hH := P.chamberFaceJointDirection_basis_inl_mem_centralSplitRange S hmin e i
  change μ H - (P.rho H : ℂ) = μ H - (α H : ℂ) - (P.rho H : ℂ)
  rw [P.rootShift_apply_of_mem_centralSplitRange hH hα, Complex.ofReal_zero, sub_zero]

end Langlands.RealReductive.ParabolicPair
