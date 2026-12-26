import Langlands.Endoscopy.Weighted.RaoForms
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Proof of the orbit polynomial from an invariant pairing -/

noncomputable section
open Classical MeasureTheory Langlands.LocalField
open scoped Matrix

universe t w z r

namespace Langlands.Endoscopy.Weighted.Unramified

namespace RaoForms

section Linear

variable {F : Type*} [Field F] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra F 𝔤]

/-- For an invariant form, `β ⁅y, a⁆ b = β y ⁅a, b⁆`. -/
theorem bracket_swap {β : LinearMap.BilinForm F 𝔤} (hinv : β.lieInvariant 𝔤) (y a b : 𝔤) :
    β ⁅y, a⁆ b = β y ⁅a, b⁆ := by
  rw [← lie_skew y a, map_neg, LinearMap.neg_apply, hinv a y b, neg_neg]

/-- On `U × U` the form `β ⁅y, a⁆ b` vanishes when one argument lies in `𝔭`. -/
theorem form_vanish {β : LinearMap.BilinForm F 𝔤} {U 𝔭 : Submodule F 𝔤} (hsymm : β.IsSymm)
    (hinv : β.lieInvariant 𝔤) (hbr : ∀ a ∈ 𝔭, ∀ b ∈ U, ⁅a, b⁆ ∈ U) {y : 𝔤}
    (hy : y ∈ β.orthogonal U) {a b : 𝔤} (ha : a ∈ U) (hb : b ∈ U) (hab : a ∈ 𝔭 ∨ b ∈ 𝔭) :
    β ⁅y, a⁆ b = 0 := by
  rw [bracket_swap hinv, hsymm.eq]
  refine hy _ ?_
  rcases hab with h | h
  · exact hbr a h b hb
  · rw [← lie_skew]
    exact U.neg_mem (hbr b h a ha)

/-- The bilinear form `(a, b) ↦ β ⁅y, a⁆ b` on `U`. -/
def adForm (β : LinearMap.BilinForm F 𝔤) (U : Submodule F 𝔤) (y : 𝔤) :
    LinearMap.BilinForm F U :=
  (β.compl₁₂ (LieAlgebra.ad F 𝔤 y) LinearMap.id).compl₁₂ U.subtype U.subtype

theorem adForm_apply (β : LinearMap.BilinForm F 𝔤) (U : Submodule F 𝔤) (y : 𝔤) (a b : U) :
    adForm β U y a b = β ⁅y, (a : 𝔤)⁆ b := by
  simp [adForm]

/-- The form `β ⁅y, a⁆ b` descends to the quotient of `U` by `U ∩ 𝔭`. -/
theorem exists_quotForm {β : LinearMap.BilinForm F 𝔤} {U 𝔭 : Submodule F 𝔤} (hsymm : β.IsSymm)
    (hinv : β.lieInvariant 𝔤) (hbr : ∀ a ∈ 𝔭, ∀ b ∈ U, ⁅a, b⁆ ∈ U) {y : 𝔤}
    (hy : y ∈ β.orthogonal U) :
    ∃ B : LinearMap.BilinForm F (U ⧸ 𝔭.comap U.subtype), ∀ a b : U,
      B (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = β ⁅y, (a : 𝔤)⁆ b := by
  refine ⟨(adForm β U y).liftQ₂ _ _ ?_ ?_, fun a b => adForm_apply β U y a b⟩
  · intro a ha
    rw [LinearMap.mem_ker]
    ext b
    simp only [adForm_apply, LinearMap.zero_apply]
    exact form_vanish hsymm hinv hbr hy a.2 b.2 (Or.inl ha)
  · intro b hb
    rw [LinearMap.mem_ker]
    ext a
    simp only [LinearMap.flip_apply, adForm_apply, LinearMap.zero_apply]
    exact form_vanish hsymm hinv hbr hy a.2 b.2 (Or.inr hb)

/-- A linear endomorphism preserving `U` and `W` preserves `U ∩ W` inside `U`. -/
theorem le_comap_restrict (f : 𝔤 →ₗ[F] 𝔤) {U W : Submodule F 𝔤} (hU : ∀ a ∈ U, f a ∈ U)
    (hW : ∀ a ∈ W, f a ∈ W) :
    W.comap U.subtype ≤ (W.comap U.subtype).comap (f.restrict hU) :=
  fun a ha => hW a ha

/-- The map induced on `U / (U ∩ W)`. -/
def quotMap (f : 𝔤 →ₗ[F] 𝔤) {U W : Submodule F 𝔤} (hU : ∀ a ∈ U, f a ∈ U)
    (hW : ∀ a ∈ W, f a ∈ W) : (U ⧸ W.comap U.subtype) →ₗ[F] (U ⧸ W.comap U.subtype) :=
  (W.comap U.subtype).mapQ _ (f.restrict hU) (le_comap_restrict f hU hW)

/-- Conjugate endomorphisms have the same determinant. -/
theorem det_eq_of_intertwine {E E' : Type*} [AddCommGroup E] [Module F E] [AddCommGroup E']
    [Module F E'] (φ : E ≃ₗ[F] E') (f : E →ₗ[F] E) (g : E' →ₗ[F] E')
    (h : ∀ v, g (φ v) = φ (f v)) : LinearMap.det g = LinearMap.det f := by
  have : g = (φ : E →ₗ[F] E') ∘ₗ f ∘ₗ (φ.symm : E' →ₗ[F] E) := by
    ext v
    simp [← h]
  rw [this, LinearMap.det_conj]

/-- An isometry of a nondegenerate form has determinant `±1`. -/
theorem det_sq_of_isometry {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (G : LinearMap.BilinForm F E) (hG : G.Nondegenerate) (f : E →ₗ[F] E)
    (hf : ∀ a b, G (f a) (f b) = G a b) : LinearMap.det f ^ 2 = 1 := by
  let e := Module.finBasis F E
  have h1 : G.comp f f = G := LinearMap.ext fun a => LinearMap.ext fun b => hf a b
  have h2 := LinearMap.BilinForm.toMatrix_comp e e G f f
  rw [h1] at h2
  have hd := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hG' := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mp hG
  apply mul_right_cancel₀ hG'
  linear_combination -hd

variable [FiniteDimensional F 𝔤]

/-- The induced map on `U / (U ∩ U^⊥)` has absolute determinant one. -/
theorem abv_det_quotMap_orthogonal (abv : AbsoluteValue F ℝ) {β : LinearMap.BilinForm F 𝔤}
    (hsymm : β.IsSymm) {U : Submodule F 𝔤} (f : 𝔤 →ₗ[F] 𝔤) (hU : ∀ a ∈ U, f a ∈ U)
    (hf : ∀ a b, β (f a) (f b) = β a b) (hV : ∀ a ∈ β.orthogonal U, f a ∈ β.orthogonal U) :
    abv (LinearMap.det (quotMap f hU hV)) = 1 := by
  set V' := (β.orthogonal U).comap U.subtype
  have h1 : V' ≤ LinearMap.ker (β.restrict U) := by
    intro a ha
    rw [LinearMap.mem_ker]
    ext b
    change β (a : 𝔤) (b : 𝔤) = 0
    rw [hsymm.eq]
    exact ha b b.2
  have h2 : V' ≤ LinearMap.ker (β.restrict U).flip := by
    intro b hb
    rw [LinearMap.mem_ker]
    ext a
    change β (a : 𝔤) (b : 𝔤) = 0
    exact hb a a.2
  let G : LinearMap.BilinForm F (U ⧸ V') := (β.restrict U).liftQ₂ V' V' h1 h2
  have hG : G.Nondegenerate := by
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro a ha
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [Submodule.Quotient.mk_eq_zero]
    intro n hn
    have := ha (Submodule.Quotient.mk ⟨n, hn⟩)
    change β (a : 𝔤) (n : 𝔤) = 0 at this
    rw [hsymm.eq]
    exact this
  have hiso : ∀ a b, G (quotMap f hU hV a) (quotMap f hU hV b) = G a b := by
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change β (f a) (f b) = β a b
    exact hf a b
  have hsq := det_sq_of_isometry G hG _ hiso
  have : abv (LinearMap.det (quotMap f hU hV)) ^ 2 = 1 := by
    rw [← map_pow, hsq, map_one]
  exact (pow_eq_one_iff_of_nonneg (abv.nonneg _) two_ne_zero).mp this

/-- The dimension of `U / (U ∩ 𝔭)`. -/
abbrev qdim (U 𝔭 : Submodule F 𝔤) : ℕ := Module.finrank F (U ⧸ 𝔭.comap U.subtype)

/-- A basis of `U / (U ∩ 𝔭)`. -/
def qbasis (U 𝔭 : Submodule F 𝔤) : Module.Basis (Fin (qdim U 𝔭)) F (U ⧸ 𝔭.comap U.subtype) :=
  Module.finBasis F _

/-- Representatives in `U` of the basis vectors. -/
def qlift (U 𝔭 : Submodule F 𝔤) (j : Fin (qdim U 𝔭)) : U :=
  Function.surjInv (Submodule.mkQ_surjective (𝔭.comap U.subtype)) (qbasis U 𝔭 j)

theorem mk_qlift (U 𝔭 : Submodule F 𝔤) (j : Fin (qdim U 𝔭)) :
    Submodule.Quotient.mk (qlift U 𝔭 j) = qbasis U 𝔭 j :=
  Function.surjInv_eq (Submodule.mkQ_surjective _) _

/-- The matrix of `β ⁅y, a⁆ b` on the representatives. -/
def formMatrix (β : LinearMap.BilinForm F 𝔤) (U 𝔭 : Submodule F 𝔤) (y : 𝔤) :
    Matrix (Fin (qdim U 𝔭)) (Fin (qdim U 𝔭)) F :=
  Matrix.of fun j k => β ⁅y, (qlift U 𝔭 j : 𝔤)⁆ (qlift U 𝔭 k)

theorem formMatrix_eq {β : LinearMap.BilinForm F 𝔤} {U 𝔭 : Submodule F 𝔤} {y : 𝔤}
    (B : LinearMap.BilinForm F (U ⧸ 𝔭.comap U.subtype))
    (hB : ∀ a b : U, B (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = β ⁅y, (a : 𝔤)⁆ b) :
    formMatrix β U 𝔭 y = LinearMap.BilinForm.toMatrix (qbasis U 𝔭) B := by
  ext j k
  rw [LinearMap.BilinForm.toMatrix_apply, ← mk_qlift, ← mk_qlift, hB]
  rfl

/-- The radical criterion. -/
theorem det_formMatrix_ne_zero_iff {β : LinearMap.BilinForm F 𝔤} {U 𝔭 : Submodule F 𝔤}
    (hsymm : β.IsSymm) (hinv : β.lieInvariant 𝔤) (hbr : ∀ a ∈ 𝔭, ∀ b ∈ U, ⁅a, b⁆ ∈ U)
    {y : 𝔤} (hy : y ∈ β.orthogonal U) :
    (formMatrix β U 𝔭 y).det ≠ 0 ↔ ∀ a ∈ U, ⁅y, a⁆ ∈ β.orthogonal U → a ∈ 𝔭 := by
  obtain ⟨B, hB⟩ := exists_quotForm hsymm hinv hbr hy
  rw [formMatrix_eq B hB, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
  constructor
  · intro hnd a ha hya
    have h0 := hnd.1 (Submodule.Quotient.mk ⟨a, ha⟩) (fun b => by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [hB, hsymm.eq]
      exact hya b b.2)
    rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  · intro h
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro a ha
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine h a a.2 ?_
    intro b hb
    rw [hsymm.eq]
    have := ha (Submodule.Quotient.mk ⟨b, hb⟩)
    rwa [hB] at this

/-- The change of basis law under an automorphism. -/
theorem formMatrix_transform {β : LinearMap.BilinForm F 𝔤} {U 𝔭 : Submodule F 𝔤}
    (hsymm : β.IsSymm) (hinv : β.lieInvariant 𝔤) (hbr : ∀ a ∈ 𝔭, ∀ b ∈ U, ⁅a, b⁆ ∈ U)
    (A : 𝔤 ≃ₗ⁅F⁆ 𝔤) (hAβ : ∀ a b, β (A a) (A b) = β a b)
    (hAU : ∀ a ∈ U, A.toLinearEquiv.toLinearMap a ∈ U)
    (hAp : ∀ a ∈ 𝔭, A.toLinearEquiv.toLinearMap a ∈ 𝔭) {y : 𝔤}
    (hy : y ∈ β.orthogonal U) (hy' : A y ∈ β.orthogonal U) :
    (LinearMap.toMatrix (qbasis U 𝔭) (qbasis U 𝔭) (quotMap _ hAU hAp))ᵀ *
        formMatrix β U 𝔭 (A y) *
        LinearMap.toMatrix (qbasis U 𝔭) (qbasis U 𝔭) (quotMap _ hAU hAp) =
      formMatrix β U 𝔭 y := by
  obtain ⟨B, hB⟩ := exists_quotForm hsymm hinv hbr hy
  obtain ⟨B', hB'⟩ := exists_quotForm hsymm hinv hbr hy'
  rw [formMatrix_eq B hB, formMatrix_eq B' hB', ← LinearMap.BilinForm.toMatrix_comp]
  congr 1
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [LinearMap.BilinForm.comp_apply, quotMap, Submodule.mapQ_apply, Submodule.mapQ_apply, hB',
    hB]
  simp only [LinearMap.coe_restrict_apply, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv]
  rw [← LieEquiv.map_lie, hAβ]

/-- The determinant identity on the filtration `V ⊆ 𝔭 ⊆ U`. -/
theorem abv_det_identity (abv : AbsoluteValue F ℝ) {α : Type*} [Fintype α]
    {β : LinearMap.BilinForm F 𝔤} (hsymm : β.IsSymm) {U 𝔭 : Submodule F 𝔤}
    (i : (α → F) →ₗ[F] 𝔤) (hi : Function.Injective i)
    (hV : LinearMap.range i = β.orthogonal U) (hVp : LinearMap.range i ≤ 𝔭) (hpU : 𝔭 ≤ U)
    (A : 𝔤 ≃ₗ⁅F⁆ 𝔤) (S : 𝔭 ≃ₗ[F] 𝔭) (T : (α → F) ≃ₗ[F] (α → F))
    (hAβ : ∀ a b, β (A a) (A b) = β a b)
    (hAU : ∀ a ∈ U, A.toLinearEquiv.toLinearMap a ∈ U)
    (hAp : ∀ a ∈ 𝔭, A.toLinearEquiv.toLinearMap a ∈ 𝔭)
    (hS : ∀ a : 𝔭, (S a).val = A a.val) (hT : ∀ x, i (T x) = A (i x)) :
    abv (LinearMap.det S.toLinearMap) * abv (LinearMap.det (quotMap _ hAU hAp)) =
      abv (LinearMap.det T.toLinearMap) := by
  set f := A.toLinearEquiv.toLinearMap
  have hAV : ∀ a ∈ β.orthogonal U, f a ∈ β.orthogonal U := by
    rw [← hV]
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, hT x⟩
  have hVU : β.orthogonal U ≤ U := hV ▸ hVp.trans hpU
  have h1 := LinearMap.det_eq_det_mul_det (𝔭.comap U.subtype) (f.restrict hAU)
    (le_comap_restrict f hAU hAp)
  have h2 := LinearMap.det_eq_det_mul_det ((β.orthogonal U).comap U.subtype) (f.restrict hAU)
    (le_comap_restrict f hAU hAV)
  have hS' : LinearMap.det S.toLinearMap =
      LinearMap.det ((f.restrict hAU).restrict (le_comap_restrict f hAU hAp)) :=
    det_eq_of_intertwine (Submodule.comapSubtypeEquivOfLe hpU) _ _
      (fun v => Subtype.ext (by rw [LinearEquiv.coe_coe, hS]; rfl))
  let ψ : (α → F) ≃ₗ[F] (β.orthogonal U).comap U.subtype :=
    (LinearEquiv.ofInjective i hi).trans
      ((LinearEquiv.ofEq _ _ hV).trans (Submodule.comapSubtypeEquivOfLe hVU).symm)
  have hT' : LinearMap.det ((f.restrict hAU).restrict (le_comap_restrict f hAU hAV)) =
      LinearMap.det T.toLinearMap :=
    det_eq_of_intertwine ψ _ _
      (fun x => Subtype.ext (Subtype.ext (by
        change A (i x) = i (T x)
        exact (hT x).symm)))
  have h3 := abv_det_quotMap_orthogonal abv hsymm f hAU hAβ hAV
  have h1' : LinearMap.det (f.restrict hAU) =
      LinearMap.det ((f.restrict hAU).restrict (le_comap_restrict f hAU hAp)) *
        LinearMap.det (quotMap f hAU hAp) := h1
  have h2' : LinearMap.det (f.restrict hAU) =
      LinearMap.det ((f.restrict hAU).restrict (le_comap_restrict f hAU hAV)) *
        LinearMap.det (quotMap f hAU hAV) := h2
  rw [← map_mul, hS', ← h1', h2', hT', map_mul, h3, mul_one]

end Linear

section Poly

variable {F : Type*} [Field F] {α : Type*} [Fintype α]

/-- The linear polynomial of a linear form on `F^α`. -/
def linPoly (L : (α → F) →ₗ[F] F) : MvPolynomial α F :=
  ∑ a, MvPolynomial.C (L fun b => if a = b then 1 else 0) * MvPolynomial.X a

theorem eval_linPoly (L : (α → F) →ₗ[F] F) (x : α → F) :
    MvPolynomial.eval x (linPoly L) = L x := by
  rw [LinearMap.pi_apply_eq_sum_univ L x]
  simp only [linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤]

/-- The entries of `formMatrix` as linear forms in the coordinates. -/
def entryMap (β : LinearMap.BilinForm F 𝔤) (U 𝔭 : Submodule F 𝔤) (i : (α → F) →ₗ[F] 𝔤)
    (j k : Fin (qdim U 𝔭)) : (α → F) →ₗ[F] F where
  toFun x := β ⁅i x, (qlift U 𝔭 j : 𝔤)⁆ (qlift U 𝔭 k)
  map_add' x x' := by simp [add_lie]
  map_smul' c x := by simp [smul_lie]

/-- The orbit polynomial. -/
def orbitPoly (β : LinearMap.BilinForm F 𝔤) (U 𝔭 : Submodule F 𝔤) (i : (α → F) →ₗ[F] 𝔤) :
    MvPolynomial α F :=
  (Matrix.of fun j k => linPoly (entryMap β U 𝔭 i j k)).det

theorem eval_orbitPoly (β : LinearMap.BilinForm F 𝔤) (U 𝔭 : Submodule F 𝔤)
    (i : (α → F) →ₗ[F] 𝔤) (x : α → F) :
    MvPolynomial.eval x (orbitPoly β U 𝔭 i) = (formMatrix β U 𝔭 (i x)).det := by
  rw [orbitPoly, RingHom.map_det]
  congr 1
  ext j k
  simp [eval_linPoly, entryMap, formMatrix]

end Poly

end RaoForms

open RaoForms in
/-- The orbit polynomial from an invariant pairing. -/
theorem raoForms : RaoFormsStatement.{t, w, z, r} := by
  intro M _ _ _ _ Y C Q hQ F _ _ _ _ α _ O ξ 𝔤 _ _ _ β U 𝔭 i hsymm hnd hinv hi hV hVp hpU hbr
    x₀ hx₀ hx₀br hq
  have hyi : ∀ x, i x ∈ β.orthogonal U := fun x => hV ▸ LinearMap.mem_range_self i x
  refine ⟨orbitPoly β U 𝔭 i, ?_, ?_, ?_, ?_⟩
  · rw [eval_orbitPoly, det_formMatrix_ne_zero_iff hsymm hinv hbr (hyi x₀)]
    intro a ha hya
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hsymm.isRefl 𝔭]
    intro n hn
    have : n ∈ (fun a => ⁅i x₀, a⁆) '' (U : Set 𝔤) := by rw [hx₀br]; exact hn
    obtain ⟨u, hu, rfl⟩ := this
    rw [hinv, hya u hu, neg_zero]
  · intro hα
    have hx : i x₀ = 0 := by rw [show x₀ = 0 from Subsingleton.elim _ _, map_zero]
    have hU : ∀ a ∈ U, a ∈ 𝔭 := by
      intro a _
      rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hsymm.isRefl 𝔭]
      intro n hn
      have : n ∈ (fun a => ⁅i x₀, a⁆) '' (U : Set 𝔤) := by rw [hx₀br]; exact hn
      obtain ⟨u, -, rfl⟩ := this
      simp [hx]
    have htop : 𝔭.comap U.subtype = ⊤ := eq_top_iff.mpr fun a _ => hU a a.2
    have hsub : Subsingleton (U ⧸ 𝔭.comap U.subtype) := by
      rw [htop]
      infer_instance
    have h0 : qdim U 𝔭 = 0 := Module.finrank_zero_of_subsingleton
    have : IsEmpty (Fin (qdim U 𝔭)) := by rw [h0]; infer_instance
    exact Matrix.det_isEmpty
  · intro x
    rw [eval_orbitPoly, det_formMatrix_ne_zero_iff hsymm hinv hbr (hyi x), hV]
  · refine ⟨Fin (qdim U 𝔭), inferInstance, fun x => formMatrix β U 𝔭 (i x),
      fun x _ => by convert (eval_orbitPoly β U 𝔭 i x).symm, ?_⟩
    intro q
    obtain ⟨A, S, T, hAβ, hAU, hS, hT, hΔ, hTO, hξ⟩ := hq q
    have hAU' : ∀ a ∈ U, A.toLinearEquiv.toLinearMap a ∈ U := by
      intro a ha
      change A a ∈ U
      rw [← SetLike.mem_coe, ← hAU]
      exact Set.mem_image_of_mem A ha
    have hAp : ∀ a ∈ 𝔭, A.toLinearEquiv.toLinearMap a ∈ 𝔭 := by
      intro a ha
      change A a ∈ 𝔭
      rw [← hS ⟨a, ha⟩]
      exact (S ⟨a, ha⟩).2
    refine ⟨T, LinearMap.toMatrix (qbasis U 𝔭) (qbasis U 𝔭) (quotMap _ hAU' hAp), hTO, hξ,
      ?_, ?_⟩
    · intro x _
      dsimp only
      rw [hT]
      exact formMatrix_transform hsymm hinv hbr A hAβ hAU' hAp (hyi x) (hT x ▸ hyi (T x))
    · have hid := abv_det_identity (residueNormalizedAbsoluteValue F) hsymm i hi hV hVp hpU
        A S T hAβ hAU' hAp hS hT
      have hS0 : residueNormalizedAbsoluteValue F (LinearMap.det S.toLinearMap) ≠ 0 :=
        (AbsoluteValue.ne_zero_iff _).mpr (LinearEquiv.isUnit_det' S).ne_zero
      rw [hΔ, ← hid, ← mul_assoc, inv_mul_cancel₀ hS0, one_mul]
      congr 1
      convert (LinearMap.det_toMatrix (qbasis U 𝔭) (quotMap _ hAU' hAp)).symm

end Langlands.Endoscopy.Weighted.Unramified
