import Langlands.AlgebraicGeometry.NormalizationKernel.GeometryChart
import Langlands.AlgebraicGeometry.NormalizationKernel.Conductor

/-! # Conductor reduction on affine tests of the normalization -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationKernel

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (.of k)) (ξ : Z ⟶ Y)
  (T : Over (Spec (.of k)))

/-- The chart on the test scheme product. -/
abbrev testOpen (V : Y.Opens) := pullback.fst y T.hom ⁻¹ᵁ V

/-- The full inverse image of the chart on the normalization. -/
abbrev upperOpen (V : Y.Opens) := normalizationBaseChange y ξ T.hom ⁻¹ᵁ testOpen y T V

theorem upperOpen_eq (V : Y.Opens) :
    upperOpen y ξ T V = testOpen (ξ ≫ y) T (ξ ⁻¹ᵁ V) := by
  simp only [upperOpen, testOpen, ← Scheme.Hom.comp_preimage,
    fst_comp_eq_normalizationBaseChange_comp_fst]

variable {T} {T' : Over (Spec (.of k))}

theorem change_upperOpen (p : T' ⟶ T) (V : Y.Opens) :
    upperOpen y ξ T' V = change (ξ ≫ y) p ⁻¹ᵁ upperOpen y ξ T V := by
  rw [upperOpen_eq, upperOpen_eq]
  have hf : change (ξ ≫ y) p ≫ pullback.fst (ξ ≫ y) T.hom =
      pullback.fst (ξ ≫ y) T'.hom := by simp [change]
  unfold testOpen
  rw [← Scheme.Hom.comp_preimage (change (ξ ≫ y) p), hf]

/-- A cover and a single finite conductor reduction compatible with all affine tests. -/
structure Geometry (C D : Type u) [CommRing C] [CommRing D] [Algebra k C] [Algebra k D] where
  U : Y.Opens
  V : Y.Opens
  cover : U ⊔ V = ⊤
  iso (T : Over (Spec (.of k))) : IsIso (normalizationBaseChange y ξ T.hom ∣_ testOpen y T U)
  inj (T : Over (Spec (.of k))) (W : (pullback y T.hom).Opens) :
    Function.Injective ((normalizationBaseChange y ξ T.hom).app W)
  affine (T : Over (Spec (.of k))) [IsAffine T.left] : IsAffineOpen (testOpen y T V)
  f : C →ₐ[k] D
  g : D →ₗ[k] NormalizationDefectSections y ξ
  exact : Function.Exact f.toLinearMap g
  onto : Function.Surjective g
  β (T : Over (Spec (.of k))) [IsAffine T.left] :
    Γ(pullback (ξ ≫ y) T.hom, upperOpen y ξ T V) →+* ((algΓ (.of k)).obj T).unop ⊗[k] residue g
  reduces (T : Over (Spec (.of k))) [IsAffine T.left] :
    Reduces ((normalizationBaseChange y ξ T.hom).app (testOpen y T V)).hom
      (extend ((algΓ (.of k)).obj T).unop (inclusion f g)).toRingHom (β T)
  natural {T T' : Over (Spec (.of k))} [IsAffine T.left] [IsAffine T'.left] (p : T' ⟶ T)
      (d : Γ(pullback (ξ ≫ y) T.hom, upperOpen y ξ T V)) :
    β T' ((change (ξ ≫ y) p).appLE _ _ (change_upperOpen y ξ p V).le d) =
      coeff (residue g) ((algΓ (.of k)).map p).unop.hom (β T d)

variable (T)

/-- Identify the sections on an affine rectangle by the pushout of its two rings. -/
private theorem exists_test_equiv [IsAffine T.left] {V : Y.Opens} (hV : IsAffineOpen V)
    {W : (pullback y T.hom).Opens} (eW : W = testOpen y T V) :
    letI := chartAlgebra y V
    ∃ e : ((algΓ (.of k)).obj T).unop ⊗[k] Γ(Y, V) ≃+* Γ(pullback y T.hom, W),
      ∀ r a, e (r ⊗ₜ[k] a) = (pullback.snd y T.hom).appLE ⊤ W le_top r *
        (pullback.fst y T.hom).appLE V W eW.le a := by
  let := chartAlgebra y V
  let R := ((algΓ (.of k)).obj T).unop
  let l := (pullback.snd y T.hom).appLE ⊤ W le_top
  let r := (pullback.fst y T.hom).appLE V W eW.le
  have hW : W = pullback.fst y T.hom ⁻¹ᵁ V ⊓ pullback.snd y T.hom ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top, inf_eq_left.mpr le_top]; exact eW
  have hp := IsPullback.of_hasPullback y T.hom
  have h : IsPushout (y.appLE ⊤ V le_top) (T.hom.appLE ⊤ ⊤ le_top) r l :=
    (isIso_pushoutSection_iff hp le_top le_top hW).mp
      (isIso_pushoutSection_of_isAffineOpen hp le_top le_top hW
        (isAffineOpen_top _) (isAffineOpen_top _) hV)
  have H : IsPushout (CommRingCat.ofHom (algebraMap k R))
      (CommRingCat.ofHom (algebraMap k Γ(Y, V))) l r := by
    apply h.flip.of_iso' (Scheme.ΓSpecIso (.of k)).symm (.refl _) (.refl _) (.refl _)
    · rw [Iso.refl_hom, Category.comp_id]
      change _ = (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.app ⊤
      rw [Scheme.Hom.app_eq_appLE]; rfl
    · rw [Iso.refl_hom, Category.comp_id]; rfl
    · simp
    · simp
  let H₀ := CommRingCat.isPushout_tensorProduct k R Γ(Y, V)
  let e : R ⊗[k] Γ(Y, V) ≃+* Γ(pullback y T.hom, W) :=
    (H₀.isoIsPushout _ _ H).commRingCatIsoToRingEquiv
  have hl (b : R) : e (b ⊗ₜ[k] (1 : Γ(Y, V))) = l b :=
    congrArg (fun q : Γ(T.left, ⊤) ⟶ Γ(pullback y T.hom, W) => q b)
      (H₀.inl_isoIsPushout_hom _ _ H)
  have hr (a : Γ(Y, V)) : e ((1 : R) ⊗ₜ[k] a) = r a :=
    congrArg (fun q : Γ(Y, V) ⟶ Γ(pullback y T.hom, W) => q a)
      (H₀.inr_isoIsPushout_hom _ _ H)
  refine ⟨e, fun b a => ?_⟩
  change e (b ⊗ₜ[k] a) = l b * r a
  rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def testEquiv [IsAffine T.left] {V : Y.Opens} (hV : IsAffineOpen V)
    {W : (pullback y T.hom).Opens} (eW : W = testOpen y T V) :
    letI := chartAlgebra y V
    ((algΓ (.of k)).obj T).unop ⊗[k] Γ(Y, V) ≃+* Γ(pullback y T.hom, W) :=
  (exists_test_equiv y T hV eW).choose

private theorem testEquiv_tmul [IsAffine T.left] {V : Y.Opens} (hV : IsAffineOpen V)
    {W : (pullback y T.hom).Opens} (eW : W = testOpen y T V) :
    letI := chartAlgebra y V
    ∀ r a, testEquiv y T hV eW (r ⊗ₜ[k] a) = (pullback.snd y T.hom).appLE ⊤ W le_top r *
      (pullback.fst y T.hom).appLE V W eW.le a :=
  (exists_test_equiv y T hV eW).choose_spec

private theorem appLE_congr_hom {X X' : Scheme.{u}} {f g : X ⟶ X'} (e : f = g)
    {U : X'.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by subst g; rfl

/-- In the tensor coordinates the normalization map acts on the curve factor. -/
private theorem testEquiv_extend [IsAffine T.left] {V : Y.Opens} (hV : IsAffineOpen V)
    (hZ : IsAffineOpen (ξ ⁻¹ᵁ V)) :
    letI := chartAlgebra y V
    letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
    ∀ a, ((normalizationBaseChange y ξ T.hom).app (testOpen y T V)).hom
        (testEquiv y T hV rfl a) =
      testEquiv (ξ ≫ y) T hZ (upperOpen_eq y ξ T V)
        (extend ((algΓ (.of k)).obj T).unop (chartMap y ξ V) a) := by
  let := chartAlgebra y V
  let := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
  intro a
  induction a using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul b c =>
    have hl : (pullback.snd y T.hom).appLE ⊤ (testOpen y T V) le_top ≫
        (normalizationBaseChange y ξ T.hom).app (testOpen y T V) =
        (pullback.snd (ξ ≫ y) T.hom).appLE ⊤ (upperOpen y ξ T V) le_top := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom (by simp [normalizationBaseChange]) _ _
    have hr : (pullback.fst y T.hom).appLE V (testOpen y T V) le_rfl ≫
        (normalizationBaseChange y ξ T.hom).app (testOpen y T V) =
        ξ.app V ≫ (pullback.fst (ξ ≫ y) T.hom).appLE (ξ ⁻¹ᵁ V) (upperOpen y ξ T V)
          (upperOpen_eq y ξ T V).le := by
      rw [Scheme.Hom.app_eq_appLE, ξ.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom (fst_comp_eq_normalizationBaseChange_comp_fst y ξ T.hom).symm _ _
    rw [testEquiv_tmul, map_mul, extend, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, testEquiv_tmul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) b)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) c)

variable {T}

/-- In the same coordinates a morphism of affine tests acts on the parameter factor. -/
private theorem testEquiv_coeff [IsAffine T.left] [IsAffine T'.left] (p : T' ⟶ T)
    {V : Y.Opens} (hV : IsAffineOpen V) {W : (pullback y T.hom).Opens}
    {W' : (pullback y T'.hom).Opens} (eW : W = testOpen y T V) (eW' : W' = testOpen y T' V)
    (h : W' ≤ change y p ⁻¹ᵁ W) :
    letI := chartAlgebra y V
    ∀ a, ((change y p).appLE W W' h).hom (testEquiv y T hV eW a) =
      testEquiv y T' hV eW' (coeff Γ(Y, V) ((algΓ (.of k)).map p).unop.hom a) := by
  let := chartAlgebra y V
  intro a
  induction a using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul b c =>
    have hl : (pullback.snd y T.hom).appLE ⊤ W le_top ≫ (change y p).appLE W W' h =
        p.left.app ⊤ ≫ (pullback.snd y T'.hom).appLE ⊤ W' le_top := by
      have ht : p.left.app ⊤ = p.left.appLE ⊤ ⊤ le_top := p.left.app_eq_appLE
      rw [ht, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom (by simp [change]) _ _
    have hr : (pullback.fst y T.hom).appLE V W eW.le ≫ (change y p).appLE W W' h =
        (pullback.fst y T'.hom).appLE V W' eW'.le := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom (by simp [change]) _ _
    rw [testEquiv_tmul, map_mul, coeff, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, testEquiv_tmul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) b)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) c)

/-- Transport the criterion for belonging to the lower ring through chart isomorphisms. -/
private theorem Reduces.transport {C D C' D' A B : Type u} [CommRing C] [CommRing D]
    [CommRing C'] [CommRing D'] [CommRing A] [CommRing B] {f : C →+* D} {i : A →+* B}
    {β : D →+* B} (h : Reduces f i β) (e : C ≃+* C') (e' : D ≃+* D') (f' : C' →+* D')
    (H : ∀ a, f' (e a) = e' (f a)) : Reduces f' i (β.comp e'.symm.toRingHom) := by
  refine ⟨h.onto.comp e'.symm.surjective, fun d => ?_, h.auxiliary⟩
  change (∃ a, i a = β (e'.symm d)) ↔ _
  rw [h.detect]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rw [H, ha, RingEquiv.apply_symm_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e.symm a, e'.injective (by rw [← H, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply])⟩

variable (T) {V : Y.Opens}

/-- Reduction of a function upstairs, in the chart coordinates. -/
private def testReduction [IsAffine T.left] (hZ : IsAffineOpen (ξ ⁻¹ᵁ V))
    (g : letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
         Γ(Z, ξ ⁻¹ᵁ V) →ₗ[k] NormalizationDefectSections y ξ) :
    letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
    Γ(pullback (ξ ≫ y) T.hom, upperOpen y ξ T V) →+* ((algΓ (.of k)).obj T).unop ⊗[k] residue g :=
  letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
  (extend ((algΓ (.of k)).obj T).unop (reduce g)).toRingHom.comp
    (testEquiv (ξ ≫ y) T hZ (upperOpen_eq y ξ T V)).symm.toRingHom

variable {T}

private theorem testReduction_natural [IsAffine T.left] [IsAffine T'.left]
    (hZ : IsAffineOpen (ξ ⁻¹ᵁ V))
    (g : letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
         Γ(Z, ξ ⁻¹ᵁ V) →ₗ[k] NormalizationDefectSections y ξ)
    (p : T' ⟶ T) (d : Γ(pullback (ξ ≫ y) T.hom, upperOpen y ξ T V)) :
    letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
    testReduction y ξ T' hZ g ((change (ξ ≫ y) p).appLE _ _ (change_upperOpen y ξ p V).le d) =
      coeff (residue g) ((algΓ (.of k)).map p).unop.hom (testReduction y ξ T hZ g d) := by
  let := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
  obtain ⟨a, rfl⟩ := (testEquiv (ξ ≫ y) T hZ (upperOpen_eq y ξ T V)).surjective d
  have he := testEquiv_coeff (ξ ≫ y) p hZ (upperOpen_eq y ξ T V) (upperOpen_eq y ξ T' V)
    (change_upperOpen y ξ p V).le a
  let e := testEquiv (ξ ≫ y) T hZ (upperOpen_eq y ξ T V)
  let e' := testEquiv (ξ ≫ y) T' hZ (upperOpen_eq y ξ T' V)
  change extend ((algΓ (.of k)).obj T').unop (reduce g)
      (e'.symm (((change (ξ ≫ y) p).appLE _ _ (change_upperOpen y ξ p V).le).hom (e a))) =
    coeff (residue g) ((algΓ (.of k)).map p).unop.hom
      (extend ((algΓ (.of k)).obj T).unop (reduce g) (e.symm (e a)))
  rw [he, e'.symm_apply_apply, e.symm_apply_apply, coeff_extend]

/-- On a projective pure curve the normalization admits compatible conductor reduction
on every affine test, with finite-dimensional additive defect. -/
theorem exists_geometry [IsAlgClosed k] [IsReduced Y] (hy : StacksIsProjective y)
    (hd : SchemeFiberGeometry.HasPureDimension Y 1) (hξ : IsCurveNormalization ξ) :
    Module.Finite k (NormalizationDefectSections y ξ) ∧
    ∃ (C D : Type u) (_ : CommRing C) (_ : CommRing D) (_ : Algebra k C) (_ : Algebra k D),
      Nonempty (Geometry y ξ C D) := by
  have := hy.isProper
  have := hξ.1
  have hfin := finite_defect y ξ
  obtain ⟨U, V, -, hi, hv, h⟩ := exists_chart y ξ hy hd hξ
  have hZ := hv.preimage ξ
  let := chartAlgebra y V
  let := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
  obtain ⟨g, he, hg⟩ := exists_projection y ξ hv h
  refine ⟨hfin, Γ(Y, V), Γ(Z, ξ ⁻¹ᵁ V), inferInstance, inferInstance,
    chartAlgebra y V, chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V), ⟨{
      U := U, V := V, cover := ?_
      iso := fun T => iso_over_change y ξ T.hom U
      inj := fun T => app_injective y ξ hy hξ T.hom
      affine := fun T _ => by
        have : IsAffineHom (pullback.fst y T.hom) :=
          MorphismProperty.of_isPullback (IsPullback.of_hasPullback y T.hom).flip
            (inferInstance : IsAffineHom T.hom)
        exact hv.preimage _
      f := chartMap y ξ V, g := g, exact := he, onto := hg
      β := fun T _ => testReduction y ξ T hZ g
      reduces := ?_
      natural := fun p d => testReduction_natural y ξ hZ g p d }⟩⟩
  · refine top_unique fun x _ => ?_
    exact or_iff_not_imp_left.mpr fun hx => h hx
  · intro T _
    exact (reduces_extended (chartMap y ξ V) g ((algΓ (.of k)).obj T).unop he hg).transport
      (testEquiv y T hv rfl) (testEquiv (ξ ≫ y) T hZ (upperOpen_eq y ξ T V)) _
      (testEquiv_extend y ξ T hv hZ)

end Langlands.AlgebraicGeometry.NormalizationKernel
