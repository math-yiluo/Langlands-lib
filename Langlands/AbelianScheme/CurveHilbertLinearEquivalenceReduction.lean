import Langlands.AbelianScheme.CurveHilbertPencil
import Langlands.AbelianScheme.ProjectiveLineChartGluing
import Langlands.AbelianScheme.CurveHilbertLinearEquivalenceStatement
import Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement

/-! # Constancy on linear systems from constancy on the projective line -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme.CurveHilbertPencil

section Picard

variable {X : Scheme.{u}}

open Classical in
/-- The class `𝒪_X(D) = Iᵛ` in `Pic X` of an invertible ideal sheaf `I = 𝒪_X(-D)`, and `1` for a
non-invertible ideal sheaf. -/
def dualClass (I : X.IdealSheafData) : X.Pic :=
  if h : I.IsInvertible then
    haveI := h.isInvertible_dual_toModules
    Pic.ofIsInvertible I.toModulesᵛ
  else 1

lemma dualClass_of_isInvertible {I : X.IdealSheafData} (h : I.IsInvertible) :
    haveI := h.isInvertible_dual_toModules
    dualClass I = Pic.ofIsInvertible I.toModulesᵛ := by
  simp only [dualClass, h, ↓reduceDIte]

lemma dualClass_eq_inv {I : X.IdealSheafData} (h : I.IsInvertible) :
    haveI := h.isInvertible_toModules
    dualClass I = (Pic.ofIsInvertible I.toModules)⁻¹ := by
  have := h.isInvertible_toModules
  rw [dualClass_of_isInvertible h, Pic.ofIsInvertible_dual]

/-- `𝒪(D + D') = 𝒪(D) ⊗ 𝒪(D')` for effective Cartier divisors `D`, `D'`. -/
lemma dualClass_mul {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    dualClass (I * J) = dualClass I * dualClass J := by
  have := hI.isInvertible_toModules
  have := hJ.isInvertible_toModules
  have := (hI.mul hJ).isInvertible_toModules
  obtain ⟨e⟩ := hI.nonempty_toModules_iso_dual_tensorObj_mul hJ
  have h := Pic.ofIsInvertible_eq_of_iso e
  rw [Pic.ofIsInvertible_tensorObj, Pic.ofIsInvertible_dual] at h
  rw [dualClass_eq_inv hI, dualClass_eq_inv hJ, dualClass_eq_inv (hI.mul hJ), h, mul_inv_rev,
    inv_inv, mul_inv_cancel_right]

lemma dualClass_top : dualClass (⊤ : X.IdealSheafData) = 1 := by
  have h := dualClass_mul (IdealSheafData.isInvertible_top (X := X))
    IdealSheafData.isInvertible_top
  rw [IdealSheafData.top_mul] at h
  exact left_eq_mul.mp h

lemma isInvertible_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (hI : ∀ i ∈ s, (I i).IsInvertible) : (∏ i ∈ s, I i).IsInvertible := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IdealSheafData.isInvertible_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hI i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hI j (Finset.mem_insert_of_mem hj))

lemma dualClass_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (hI : ∀ i ∈ s, (I i).IsInvertible) : dualClass (∏ i ∈ s, I i) = ∏ i ∈ s, dualClass (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact dualClass_top
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, (I j).IsInvertible := fun j hj ↦ hI j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      dualClass_mul (hI i (Finset.mem_insert_self i s)) (isInvertible_prod s I hs), ih hs]

end Picard

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

lemma abelClass_eq_dualClass [SmoothOfRelativeDimension 1 c] {d : ℕ} {T : Over (Spec (.of k))}
    (D : (hilbertPresheaf c d).obj (.op T)) : abelClass c D = dualClass D.1 :=
  (dualClass_of_isInvertible D.2.isInvertible).symm

lemma hilbertPresheaf_map_coe {d : ℕ} {T T' : Over (Spec (.of k))} (f : T' ⟶ T)
    (D : (hilbertPresheaf c d).obj (.op T)) :
    ((hilbertPresheaf c d).map f.op D).1 = D.1.comap (baseChangeMap c f) :=
  rfl

/-- **The pencil through two divisors as a morphism `ℙ¹_T ⟶ Hilb^d_{C/k}`.** Let `T` be the
spectrum of a field and `σ₁ σ₂ : M ⟶ L` morphisms of invertible modules on `C_T` whose zero
schemes are two distinct points `D ≠ D'` of `Hilb^d_{C/k}(T)`. Then there is a morphism
`F : ℙ¹_T ⟶ H` of `k`-schemes to the representing scheme `H` taking the value `D` at `0` and
`D'` at `∞`. -/
lemma exists_projectiveLine_hilbert [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] {d : ℕ} {T : Over (Spec (.of k))} [IsAffine T.left]
    [Subsingleton T.left] [IsIntegral T.left] {M L : (pullback c T.hom).Modules}
    [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L]
    {σ₁ σ₂ : M ⟶ L} {D D' : (hilbertPresheaf c d).obj (.op T)}
    (h₁ : Modules.Hom.zeroLocus σ₁ = D.1) (h₂ : Modules.Hom.zeroLocus σ₂ = D'.1)
    (hne : D.1 ≠ D'.1) {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H) :
    ∃ F : ProjectiveLine T.left ⟶ H.left,
      F ≫ H.hom = ProjectiveLine T.left ↘ T.left ≫ T.hom ∧
      AffineSpace.zeroSection PUnit.{u + 1} T.left ≫ ProjectiveLine.affineChart T.left ≫ F =
        (e.homEquiv.symm D).left ∧
      ProjectiveLine.infinity T.left ≫ F = (e.homEquiv.symm D').left := by
  let P₀ : (hilbertPresheaf c d).obj (.op (line T)) :=
    ⟨_, isHilbertSubscheme_pencil c h₁ h₂ hne⟩
  let PI : (hilbertPresheaf c d).obj (.op (line T)) :=
    ⟨_, isHilbertSubscheme_pencil c h₂ h₁ (Ne.symm hne)⟩
  have hov : lineUnitsι T ≫ e.homEquiv.symm P₀ = lineUnitsInv T ≫ e.homEquiv.symm PI := by
    rw [e.comp_homEquiv_symm, e.comp_homEquiv_symm]
    refine congrArg e.homEquiv.symm (Subtype.ext ?_)
    rw [hilbertPresheaf_map_coe, hilbertPresheaf_map_coe]
    exact comap_lineUnits_zeroLocus_pencilHom c σ₁ σ₂
  have hz₀ : lineZero T ≫ e.homEquiv.symm P₀ = e.homEquiv.symm D := by
    rw [e.comp_homEquiv_symm]
    refine congrArg e.homEquiv.symm (Subtype.ext ?_)
    rw [hilbertPresheaf_map_coe]
    exact (comap_lineZero_zeroLocus_pencilHom c σ₁ σ₂).trans h₁
  have hzI : lineZero T ≫ e.homEquiv.symm PI = e.homEquiv.symm D' := by
    rw [e.comp_homEquiv_symm]
    refine congrArg e.homEquiv.symm (Subtype.ext ?_)
    rw [hilbertPresheaf_map_coe]
    exact (comap_lineZero_zeroLocus_pencilHom c σ₂ σ₁).trans h₂
  obtain ⟨F, hF₀, hFI⟩ := exists_projectiveLine_glue T.left (e.homEquiv.symm P₀).left
    (e.homEquiv.symm PI).left (congrArg CommaMorphism.left hov)
  refine ⟨F, ?_, ?_, ?_⟩
  · apply projectiveLine_hom_ext
    · rw [reassoc_of% hF₀, Over.w, ← Category.assoc, ProjectiveLine.affineChart_over]
      rfl
    · rw [reassoc_of% hFI, Over.w, ← Category.assoc, ProjectiveLine.infinityChart_over]
      rfl
  · rw [hF₀, ← hz₀]
    rfl
  · rw [ProjectiveLine.infinity, Category.assoc, hFI, ← hzI]
    rfl

/-- **Constancy on linear systems from constancy on the projective line.** If every morphism from
`ℙ¹_K` to an abelian variety over a field `K` is constant, then every morphism
`s : Hilb^d_{C/k} ×_k Y ⟶ B` to an abelian variety takes the same value at linearly equivalent
split divisors. -/
theorem curveHilbertLinearEquivalence_of_projectiveLineAbelianConstant
    (hA : ProjectiveLineAbelianConstantStatement.{u}) :
    CurveHilbertLinearEquivalenceStatement.{u} := by
  intro k _ C c _ _ _ d H e B Y s K _ _ _ T hT x x' hx hx' D D' y hD hD' hcls
  have hab : abelClass c D = abelClass c D' := by
    rw [abelClass_eq_dualClass, abelClass_eq_dualClass, hD, hD',
      dualClass_prod _ _ fun i _ ↦ (curveGraphDivisor c (x i) (hx i)).2.isInvertible,
      dualClass_prod _ _ fun i _ ↦ (curveGraphDivisor c (x' i) (hx' i)).2.isInvertible]
    simpa only [abelClass_eq_dualClass] using hcls
  by_cases hDD : D.1 = D'.1
  · rw [Subtype.ext hDD]
  have := D.2.isInvertible.isInvertible_dual_toModules
  have := D'.2.isInvertible.isInvertible_dual_toModules
  obtain ⟨φ⟩ := Pic.nonempty_iso_of_ofIsInvertible_eq (M := D.1.toModulesᵛ)
    (N := D'.1.toModulesᵛ) hab
  obtain ⟨σ₁, h₁⟩ := D.2.isInvertible.exists_zeroLocus_eq
  obtain ⟨σ₂, h₂⟩ := D'.2.isInvertible.exists_zeroLocus_eq_of_iso φ.symm
  have := Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ (pullback c T.hom).Modules)
  have := Modules.IsInvertible.sheafOfModules_isInvertible D.1.toModulesᵛ
  have : IsAffine T.left := by subst hT; exact inferInstanceAs (IsAffine (Spec (.of K)))
  have : IsIntegral T.left := by subst hT; exact inferInstanceAs (IsIntegral (Spec (.of K)))
  have : Subsingleton T.left := by
    subst hT; exact inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨f, hfo, hf₀, hfI⟩ := exists_projectiveLine_hilbert c h₁ h₂ hDD e
  subst hT
  let t : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let π : ProjectiveLine (Spec (.of K)) ⟶ Spec (.of K) :=
    ProjectiveLine (Spec (.of K)) ↘ Spec (.of K)
  let Fo : Over.mk (π ≫ t) ⟶ H := Over.homMk f hfo
  let πo : Over.mk (π ≫ t) ⟶ Over.mk t := Over.homMk π rfl
  let Φ : Over.mk (π ≫ t) ⟶ B.X := lift Fo (πo ≫ y) ≫ s
  let Φ' : ProjectiveLine (Spec (.of K)) ⟶ ((AbelianScheme.baseChange t).obj B).X.left :=
    pullback.lift Φ.left π (Over.w Φ)
  obtain ⟨z, hz⟩ := hA K ((AbelianScheme.baseChange t).obj B) Φ' (pullback.lift_snd _ _ _)
  have hΦ : Φ.left = π ≫ z ≫ pullback.fst B.X.hom t := by
    rw [← Category.assoc, ← hz]
    exact (pullback.lift_fst _ _ _).symm
  have hpt (p : Spec (.of K) ⟶ ProjectiveLine (Spec (.of K))) (hp : p ≫ π = 𝟙 _)
      (g : Over.mk t ⟶ H) (hg : p ≫ f = g.left) :
      (lift g y ≫ s).left = z ≫ pullback.fst B.X.hom t := by
    let po : Over.mk t ⟶ Over.mk (π ≫ t) := Over.homMk p (by simp [reassoc_of% hp])
    have hpo : po ≫ Φ = lift g y ≫ s := by
      rw [comp_lift_assoc]
      congr 2
      · ext1
        exact hg
      · rw [← Category.assoc]
        convert Category.id_comp y
        ext1
        exact hp
    rw [← hpo, Over.comp_left, hΦ, ← Category.assoc]
    change (p ≫ π) ≫ _ = _
    rw [hp, Category.id_comp]
  apply Over.OverMorphism.ext
  rw [hpt (AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of K)) ≫ ProjectiveLine.affineChart _)
      (by simp [π]) _ (by rw [Category.assoc]; exact hf₀),
    hpt (ProjectiveLine.infinity _) ProjectiveLine.infinity_over _ hfI]

end Langlands.AbelianScheme.CurveHilbertPencil
