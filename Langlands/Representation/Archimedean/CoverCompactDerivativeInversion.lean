import Langlands.Representation.Archimedean.CoverCompactDerivativeWords

/-!
# Inversion and compact derivative words

Pullback by inversion converts left translation into right translation.
The resulting right word estimates use finitely many left word norms.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pullback of continuous functions by inversion. -/
def compactInversionCLM : C(K, V) →L[ℝ] C(K, V) :=
  ContinuousMap.compCLM ℝ V ⟨Inv.inv, continuous_inv⟩

@[simp] theorem compactInversionCLM_apply (u : C(K, V)) (k : K) :
    compactInversionCLM u k = u k⁻¹ := rfl

@[simp] theorem compactInversionCLM_involution (u : C(K, V)) :
    compactInversionCLM (compactInversionCLM u) = u := by
  ext k
  simp

private theorem norm_comp_inv_le [CompactSpace K] (u : C(K, V)) :
    ‖compactInversionCLM u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun k => u.norm_coe_le_norm k⁻¹

@[simp] theorem norm_compactInversionCLM [CompactSpace K] (u : C(K, V)) :
    ‖compactInversionCLM u‖ = ‖u‖ :=
  le_antisymm (norm_comp_inv_le u) (by
    simpa only [compactInversionCLM_involution] using norm_comp_inv_le (compactInversionCLM u))

end Langlands.Analysis

namespace Langlands.RealReductive.RealReductiveGroup

open Function Multiplicative Langlands.Analysis

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "K" => R.coverMaximalCompact p
local notation "γ" => R.compactOneParameter p
local notation "𝔨" => R.realKAlgebra

include hp in
/-- Reversing the compact Lie direction inverts its lifted one-parameter subgroup. -/
theorem compactOneParameter_neg (X : 𝔨) (t : ℝ) :
    γ (-X) (ofAdd t) = (γ X (ofAdd t))⁻¹ := by
  rw [← map_inv, ← ofAdd_neg]
  apply Subtype.ext
  simp only [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp, neg_smul]
  change R.coverExp p (t • -(X : R.lieAlgebra)) = _
  rw [smul_neg]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompactSpace (R.coverMaximalCompact p)]

include hp in
private theorem hasDerivAt_coverCompactRightTranslate_inversion (X : 𝔨) {u du : C(K, V)}
    (h : HasDerivAt (fun t : ℝ => compactLeftTranslate (γ (-X) (ofAdd t)) u) du 0) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (compactInversionCLM u))
      (compactInversionCLM du) 0 := by
  have h' := (compactInversionCLM (V := V)).hasFDerivAt.comp_hasDerivAt 0 h
  apply h'.congr_of_eventuallyEq
  filter_upwards with t
  ext k
  simp [R.compactOneParameter_neg p hp X t]

/-- Recover right derivatives from a family of continuous left derivatives.
The basis is reversed on the inverted function so that the original left
basis directions control the resulting estimates. -/
def coverCompactRightDerivativeOfLeft {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔨)
    (D : List 𝔨 → C(K, V)) (w : List 𝔨) : C(K, V) :=
  compactInversionCLM (R.coverCompactMixedDerivative p hp (b.map (LinearEquiv.neg ℝ))
    (fun v => compactInversionCLM (D (v.map Neg.neg))) (w.map Neg.neg) [])

omit [CompactSpace (R.coverMaximalCompact p)] in
@[simp] theorem coverCompactRightDerivativeOfLeft_nil {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔨)
    (D : List 𝔨 → C(K, V)) : R.coverCompactRightDerivativeOfLeft p hp b D [] = D [] := by
  simp [coverCompactRightDerivativeOfLeft, coverCompactMixedDerivative]

variable [CompleteSpace V]

/-- Differentiating the recovered right words inserts the new direction. -/
theorem hasDerivAt_coverCompactRightDerivativeOfLeft {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0)
    (X : 𝔨) (w : List 𝔨) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t))
      (R.coverCompactRightDerivativeOfLeft p hp b D w))
      (R.coverCompactRightDerivativeOfLeft p hp b D (X :: w)) 0 := by
  let D' (v : List 𝔨) := compactInversionCLM (D (v.map Neg.neg))
  have hD' (Y : 𝔨) (v : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactRightTranslate (γ Y (ofAdd t)) (D' v)) (D' (Y :: v)) 0 :=
    R.hasDerivAt_coverCompactRightTranslate_inversion p hp Y (hD (-Y) (v.map Neg.neg))
  exact R.hasDerivAt_coverCompactRightTranslate_inversion p hp X
    (R.hasDerivAt_coverCompactLeftTranslate_mixed p hp (b.map (LinearEquiv.neg ℝ))
      D' hD' (w.map Neg.neg) (-X) [])

omit [CompleteSpace V] in
/-- The supremum norm of the recovered right derivative in a fixed direction
is bounded by a constant times the sum of the basis left derivative norms.
The constant depends on the basis and direction and is uniform in the family. -/
theorem norm_coverCompactRightDerivativeOfLeft_singleton_le {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (X : 𝔨) :
    ∃ B ≥ (0 : ℝ), ∀ D : List 𝔨 → C(K, V),
      ‖R.coverCompactRightDerivativeOfLeft p hp b D [X]‖ ≤ B * ∑ i, ‖D [b i]‖ := by
  obtain ⟨B, hB, h⟩ := R.norm_coverCompactLeftDerivativeOfBasis_le (V := V) p hp
    (b.map (LinearEquiv.neg ℝ)) (-X)
  refine ⟨B, hB, fun D => ?_⟩
  simpa only [coverCompactRightDerivativeOfLeft, List.map_cons, List.map_nil,
    norm_compactInversionCLM, coverCompactMixedDerivative, Module.Basis.map_apply,
    LinearEquiv.neg_apply, neg_neg] using
    h (fun i => compactInversionCLM (D [b i]))

omit [CompleteSpace V] in
/-- Each recovered right word is controlled by finitely many left word norms
of the same order. -/
theorem exists_norm_coverCompactRightDerivativeOfLeft_le {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (w : List 𝔨) :
    ∃ (S : Finset (List 𝔨)) (B : ℝ), 0 ≤ B ∧
      (∀ v ∈ S, v.length = w.length) ∧
      ∀ D : List 𝔨 → C(K, V),
        ‖R.coverCompactRightDerivativeOfLeft p hp b D w‖ ≤ B * ∑ v ∈ S, ‖D v‖ := by
  classical
  obtain ⟨S, B, hB, hS, h⟩ := R.exists_norm_coverCompactMixedDerivative_le (V := V) p hp
    (b.map (LinearEquiv.neg ℝ)) (w.map Neg.neg)
  let negWord : List 𝔨 → List 𝔨 := List.map Neg.neg
  have hneg : Function.Injective negWord := by
    intro u v huv
    simpa [negWord, List.map_map, comp_def] using congrArg negWord huv
  refine ⟨S.image negWord, B, hB, ?_, fun D => ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    simpa only [negWord, List.length_map] using hS u hu
  · rw [Finset.sum_image (fun _ _ _ _ he => hneg he)]
    simpa only [coverCompactRightDerivativeOfLeft, norm_compactInversionCLM,
      List.append_nil, negWord] using h (fun v => compactInversionCLM (D (negWord v))) []

end Langlands.RealReductive.RealReductiveGroup
