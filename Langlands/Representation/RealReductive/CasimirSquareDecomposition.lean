import Langlands.Representation.RealReductive.CasimirHorizontalForm
import Langlands.Representation.RealReductive.CasimirTensorInvariance

/-!
# A sum of squares from an arbitrary Casimir form

The Casimir of `B` plus twice the sum of compact squares for `-B|𝔨` is
the sum of squares in the orthogonal splitting `𝔤 = 𝔨 ⊕ 𝔨^⊥`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.CasimirTensor

variable {𝕜 : Type*} [CommRing 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M]
  {P : Type*} [AddCommGroup P] [Module 𝕜 P]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {B : LinearMap.BilinForm 𝕜 M} {e : Module.Basis ι 𝕜 M} {f : Module.Basis κ 𝕜 M}
  {s : ι → 𝕜} {t : κ → 𝕜}

/-- Evaluating the inverse-form tensor on a bilinear map is independent of the adapted basis. -/
theorem sum_smul_bilin_eq_of_adapted (hsymm : B.IsSymm)
    (he : ∀ a b, B (e a) (e b) = if a = b then s a else 0) (hs : ∀ a, s a * s a = 1)
    (hf : ∀ a b, B (f a) (f b) = if a = b then t a else 0) (ht : ∀ a, t a * t a = 1)
    (Φ : M →ₗ[𝕜] M →ₗ[𝕜] P) :
    ∑ a, s a • Φ (e a) (e a) = ∑ b, t b • Φ (f b) (f b) := by
  calc
    ∑ a, s a • Φ (e a) (e a) =
        ∑ a, ∑ b, (s a * (t b * B (e a) (f b))) • Φ (e a) (f b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        s a • Φ (e a) (e a) =
            s a • Φ (e a) (∑ b, (t b * B (e a) (f b)) • f b) :=
          congrArg (fun x => s a • Φ (e a) x) (sum_smul_form_smul hf ht (e a)).symm
        _ = _ := by simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    _ = ∑ b, ∑ a, (t b * (s a * B (f b) (e a))) • Φ (e a) (f b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hsymm.eq (e a) (f b), mul_left_comm (s a)]
    _ = ∑ b, t b • Φ (f b) (f b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      calc
        (∑ a, (t b * (s a * B (f b) (e a))) • Φ (e a) (f b)) =
            t b • Φ (∑ a, (s a * B (f b) (e a)) • e a) (f b) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            Finset.smul_sum, smul_smul]
        _ = _ := by rw [sum_smul_form_smul he hs]

end Langlands.CasimirTensor

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (B : R.CasimirForm)

private def orthonormalBasisOfForm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (F : LinearMap.BilinForm ℝ E) (hs : F.IsSymm)
    (hp : ∀ x ≠ 0, 0 < F x x) :
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E //
      ∀ i j, F (b i) (b j) = if i = j then 1 else 0} := by
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => F x y
      conj_inner_symm := fun x y => hs.eq y x
      re_inner_nonneg := fun x => by
        change 0 ≤ F x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hp x hx).le
      add_left := fun x y z => by
        simp only [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by
        change F (r • x) y = r * F x y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx => by
        by_contra h
        exact (hp x h).ne' hx }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ E from inferInstance)
  let b := stdOrthonormalBasis ℝ E
  exact ⟨b.toBasis, orthonormal_iff_ite.mp b.orthonormal⟩

private def compactBasisData :
    {b : Module.Basis (Fin (Module.finrank ℝ R.realKAlgebra)) ℝ R.realKAlgebra //
      ∀ i j, B.form (b i) (b j) = if i = j then -1 else 0} := by
  let b := orthonormalBasisOfForm (-(B.form.restrict R.realKAlgebra.toSubmodule))
    (B.isSymm.restrict _).neg (fun X hX => neg_pos.mpr <|
      B.neg_of_mem_realKAlgebra X X.property (fun h => hX (Subtype.ext h)))
  refine ⟨b.val, fun i j => ?_⟩
  have h := b.property i j
  change -B.form (b.val i) (b.val j) = _ at h
  split_ifs at h ⊢ <;> linarith

/-- A basis of the compact subalgebra orthonormal for `-B`. -/
def compactBasis : Module.Basis (Fin (Module.finrank ℝ R.realKAlgebra)) ℝ R.realKAlgebra :=
  B.compactBasisData.val

theorem form_compactBasis (i j : Fin (Module.finrank ℝ R.realKAlgebra)) :
    B.form (B.compactBasis i) (B.compactBasis j) = if i = j then -1 else 0 :=
  B.compactBasisData.property i j

private def horizontalBasisData :=
  orthonormalBasisOfForm (B.form.restrict B.horizontalSubspace) (B.isSymm.restrict _)
    (fun X hX => B.form_self_pos_of_mem_horizontalSubspace X.property (fun h => hX (Subtype.ext h)))

/-- A basis of the orthogonal complement of the compact subalgebra orthonormal for `B`. -/
def horizontalBasis :
    Module.Basis (Fin (Module.finrank ℝ B.horizontalSubspace)) ℝ B.horizontalSubspace :=
  B.horizontalBasisData.val

theorem form_horizontalBasis (i j : Fin (Module.finrank ℝ B.horizontalSubspace)) :
    B.form (B.horizontalBasis i) (B.horizontalBasis j) = if i = j then 1 else 0 :=
  B.horizontalBasisData.property i j

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" =>
  fun X : R.lieAlgebra => UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)

/-- The sum of the squares of the compact basis vectors orthonormal for `-B`. -/
def compactCasimir : U :=
  ∑ i, gen (B.compactBasis i) * gen (B.compactBasis i)

/-- The sum of the squares of the horizontal basis vectors orthonormal for `B`. -/
def horizontalSquareSum : U :=
  ∑ j, gen (B.horizontalBasis j) * gen (B.horizontalBasis j)

/-- The Casimir is the horizontal sum of squares minus the compact sum of squares. -/
theorem casimir_eq_horizontalSquareSum_sub_compactCasimir {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s) :
    R.casimir Y s = B.horizontalSquareSum - B.compactCasimir := by
  let K : Submodule ℝ R.lieAlgebra := R.realKAlgebra.toSubmodule
  let V := (B.compactBasis.prod B.horizontalBasis).map
    (Submodule.prodEquivOfIsCompl K B.horizontalSubspace B.isCompl_realKAlgebra_horizontalSubspace)
  let t : Fin (Module.finrank ℝ R.realKAlgebra) ⊕ Fin (Module.finrank ℝ B.horizontalSubspace) → ℝ :=
    Sum.elim (fun _ => -1) (fun _ => 1)
  have hl (i : Fin (Module.finrank ℝ R.realKAlgebra)) :
      V (Sum.inl i) = (B.compactBasis i : R.lieAlgebra) := by
    simp [V]
    change (B.compactBasis i : R.lieAlgebra) + 0 = _
    rw [add_zero]
  have hr (j : Fin (Module.finrank ℝ B.horizontalSubspace)) :
      V (Sum.inr j) = (B.horizontalBasis j : R.lieAlgebra) := by
    simp [V]
    change 0 + (B.horizontalBasis j : R.lieAlgebra) = _
    rw [zero_add]
  have hortho (i : Fin (Module.finrank ℝ R.realKAlgebra))
      (j : Fin (Module.finrank ℝ B.horizontalSubspace)) :
      B.form (B.compactBasis i) (B.horizontalBasis j) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.1 (B.horizontalBasis j).property _
      (B.compactBasis i).property
  have hV : ∀ a b, B.form (V a) (V b) = if a = b then t a else 0 := by
    rintro (i | j) (i' | j')
    · simp [hl, t, B.form_compactBasis]
    · simpa only [hl, hr, reduceCtorEq, ↓reduceIte] using hortho i j'
    · rw [B.isSymm.eq]
      simpa only [hl, hr, reduceCtorEq, ↓reduceIte] using hortho i' j
    · simp [hr, t, B.form_horizontalBasis]
  have ht : ∀ a, t a * t a = 1 := by
    rintro (i | j) <;> norm_num [t]
  let ιR : R.lieAlgebra →ₗ[ℝ] U :=
    ((UniversalEnvelopingAlgebra.ι ℂ).toLinearMap.restrictScalars ℝ).comp
      (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)
  let Φ := (LinearMap.mul ℝ U).compl₁₂ ιR ιR
  have h := Langlands.CasimirTensor.sum_smul_bilin_eq_of_adapted B.isSymm hY.1 hY.2 hV ht Φ
  change (∑ a, s a • (gen (Y a) * gen (Y a))) = ∑ b, t b • (gen (V b) * gen (V b)) at h
  simp only [Fintype.sum_sum_type, hl, hr, t, Sum.elim_inl, Sum.elim_inr, neg_smul,
    one_smul, Finset.sum_neg_distrib] at h
  unfold casimir horizontalSquareSum compactCasimir
  simp only [Complex.coe_smul, h, sub_eq_add_neg]
  exact add_comm _ _

/-- Adding twice the compact Casimir gives a sum of squares for the full Lie algebra. -/
theorem casimir_add_two_smul_compactCasimir {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s) :
    R.casimir Y s + 2 • B.compactCasimir = B.horizontalSquareSum + B.compactCasimir := by
  rw [B.casimir_eq_horizontalSquareSum_sub_compactCasimir hY, two_nsmul, ← add_assoc,
    sub_add_cancel]

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
