import Langlands.Stabilization.Elliptic.FirstObstructionDescent
import Langlands.GroupScheme.AffineCoordinatesFiniteType
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.GaloisCocycleScalarExtension
import Langlands.GroupScheme.Rational.NumberFieldCocycleRealTriviality
import Langlands.GroupScheme.Rational.NumberFieldInnerTypeAHasseReduction
import Langlands.GroupScheme.Rational.SimplyConnectedHasseAbsolute
import Langlands.GroupScheme.Rational.NumberFieldAbsolutelyAlmostSimpleHasseKernelProof
import Langlands.Global.AdelicGroupLocalPoints

/-! # Adelic Hasse principle over the geometric adeles -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme Global
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

section FiniteLevel

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]

/-- The inclusion of an intermediate field, tensored with the identity of `A`. -/
abbrev levelMap (E : IntermediateField k K) : E ⊗[k] A →ₐ[k] K ⊗[k] A :=
  Algebra.TensorProduct.map E.val (AlgHom.id k A)

theorem levelMap_injective (E : IntermediateField k K) :
    Function.Injective (levelMap (A := A) E) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := A) E.val.toLinearMap E.val.injective

theorem levelMap_comp_includeLeft (E : IntermediateField k K) :
    (levelMap (A := A) E).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft.comp E.val :=
  Algebra.TensorProduct.map_comp_includeLeft _ _

theorem levelMap_comp_includeRight (E : IntermediateField k K) :
    (levelMap (A := A) E).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
  ext a
  simp [Algebra.TensorProduct.includeRight_apply]

theorem levelMap_comp_coefficientConjugate (E : IntermediateField k K) [Normal k E]
    (σ : K ≃ₐ[k] K) :
    (levelMap (A := A) E).comp
        (TensorGaloisPoint.coefficientConjugate k E A (σ.restrictNormal E)) =
      (TensorGaloisPoint.coefficientConjugate k K A σ).comp (levelMap E) := by
  ext e
  · simp
    congr 1
    exact AlgEquiv.restrictNormal_commutes σ E e
  · simp

variable (G : GroupScheme (Spec (CommRingCat.of k)))

theorem affineMap_levelMap_includeLeft (E : IntermediateField k K) (c : Lie.AffinePoints G E) :
    Lie.affineMap G (levelMap (A := A) E)
        (Lie.affineMap G (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] A) c) =
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)
        (Lie.affineMap G E.val c) := by
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, levelMap_comp_includeLeft]

theorem affineMap_levelMap_extend (E : IntermediateField k K) (h : Lie.AffinePoints G A) :
    Lie.affineMap G (levelMap (A := A) E) (TensorGaloisPoint.extend k E A G h) =
      TensorGaloisPoint.extend k K A G h := by
  rw [TensorGaloisPoint.extend, TensorGaloisPoint.extend, ← Lie.affineMap_comp,
    levelMap_comp_includeRight]

theorem affineMap_levelMap_conjugate (E : IntermediateField k K) [Normal k E] (σ : K ≃ₐ[k] K)
    (x : Lie.AffinePoints G (E ⊗[k] A)) :
    Lie.affineMap G (levelMap E) (TensorGaloisPoint.conjugate k E A G (σ.restrictNormal E) x) =
      TensorGaloisPoint.conjugate k K A G σ (Lie.affineMap G (levelMap E) x) := by
  simp only [TensorGaloisPoint.conjugate, ← Lie.affineMap_comp]
  rw [levelMap_comp_coefficientConjugate]

theorem conjugate_affineMap_includeLeft (σ : K ≃ₐ[k] K) (c : Lie.AffinePoints G K) :
    TensorGaloisPoint.conjugate k K A G σ (Lie.affineMap G Algebra.TensorProduct.includeLeft c) =
      Lie.affineMap G Algebra.TensorProduct.includeLeft (GaloisPoint.conjugate k K G σ c) := by
  have h : (TensorGaloisPoint.coefficientConjugate k K A σ).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) =
      Algebra.TensorProduct.includeLeft.comp σ.toAlgHom := by
    ext x
    simp
  change Lie.affineMap G _ (Lie.affineMap G _ c) = Lie.affineMap G _ (Lie.affineMap G _ c)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, h]
  rfl

theorem conjugate_levelMap_of_mem_fixingSubgroup (E : IntermediateField k K) (σ : K ≃ₐ[k] K)
    (hσ : σ ∈ E.fixingSubgroup) (x : Lie.AffinePoints G (E ⊗[k] A)) :
    TensorGaloisPoint.conjugate k K A G σ (Lie.affineMap G (levelMap E) x) =
      Lie.affineMap G (levelMap E) x := by
  have h : (TensorGaloisPoint.coefficientConjugate k K A σ).comp (levelMap (A := A) E) =
      levelMap E := by
    ext e
    · simp
      rw [(IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ e e.2]
    · simp
  rw [TensorGaloisPoint.conjugate, ← Lie.affineMap_comp, h]

/-- A finite-dimensional subspace of a Galois extension lies in a finite Galois subextension. -/
theorem exists_finiteGalois_le [IsGalois k K] (M' : Submodule k K) [Module.Finite k M'] :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧ IsGalois k E ∧ ∀ y ∈ M', y ∈ E := by
  obtain ⟨u, hu⟩ := Module.Finite.iff_fg.mp ‹Module.Finite k M'›
  let E₀ := IntermediateField.adjoin k (u : Set K)
  have : FiniteDimensional k E₀ :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
  refine ⟨IntermediateField.normalClosure k E₀ K, inferInstance, inferInstance, ?_⟩
  intro y hy
  rw [← hu] at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact IntermediateField.le_normalClosure E₀ (IntermediateField.subset_adjoin k _ hz)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a b _ hb => exact IntermediateField.smul_mem _ hb

/-- Tensors with left factor in a subspace contained in `E` come from `E ⊗ A`. -/
theorem rTensor_subtype_mem_range (E : IntermediateField k K) (M' : Submodule k K)
    (hle : ∀ y ∈ M', y ∈ E) (z : M' ⊗[k] A) :
    M'.subtype.rTensor A z ∈ (levelMap (A := A) E).range := by
  induction z using TensorProduct.inductionOn with
  | tmul y a =>
    refine ⟨(⟨y.1, hle y.1 y.2⟩ : E) ⊗ₜ a, ?_⟩
    change levelMap (A := A) E ((⟨y.1, hle y.1 y.2⟩ : E) ⊗ₜ a) = M'.subtype y ⊗ₜ a
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  | add z w hz hw => rw [map_add]; exact add_mem hz hw

/-- The coordinates of a point lie in a subalgebra once the coordinates of the generators do. -/
theorem coord_mem_of_generators [IsAffine G.X.left] {S : Type u} [CommRing S] [Algebra k S]
    (x : Lie.AffinePoints G S) (R : Subalgebra k S)
    (t : Set (CocharacterDatum.coordAlgebra G))
    (ht : Algebra.adjoin (CommRingCat.of k) t = ⊤)
    (hgen : ∀ c ∈ t, (CocharacterDatum.coord x).hom c ∈ R) (c : CocharacterDatum.coordAlgebra G) :
    (CocharacterDatum.coord x).hom c ∈ R := by
  have hc : c ∈ Algebra.adjoin (CommRingCat.of k) t := by
    rw [ht]
    exact Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem c hc => exact hgen c hc
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact R.algebraMap_mem r
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

/-- A finite set of tensors in `K ⊗ A` lies in the image of `E ⊗ A` for a finite Galois
subextension `E` of `K`. -/
theorem exists_finiteGalois_subset_range [IsGalois k K] (s : Set (K ⊗[k] A)) (hs : s.Finite) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧ IsGalois k E ∧
      ∀ y ∈ s, y ∈ (levelMap (A := A) E).range := by
  obtain ⟨M', hM', hS⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite s hs
  obtain ⟨E, hfin, hgal, hle⟩ := exists_finiteGalois_le M'
  refine ⟨E, hfin, hgal, fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := hS hy
  exact rTensor_subtype_mem_range E M' hle z

-- Matching the instances on `E ⊗ A` coming from the intermediate field is slow.
set_option maxHeartbeats 1000000 in
/-- A point over `K ⊗ A` whose coordinates lie in the image of `E ⊗ A` is defined over
`E ⊗ A`. -/
theorem exists_levelMap_eq_of_coord_mem [IsAffine G.X.left] (E : IntermediateField k K)
    (x : Lie.AffinePoints G (K ⊗[k] A))
    (h : ∀ c, (CocharacterDatum.coord x).hom c ∈ (levelMap (A := A) E).range) :
    ∃ x₀ : Lie.AffinePoints G (E ⊗[k] A), Lie.affineMap G (levelMap E) x₀ = x :=
  CocharacterDatum.exists_affineMap_eq (G := G) _ (levelMap_injective (A := A) E) x h

-- Matching the instances on `K ⊗ A` coming from the tensor product is slow.
set_option maxHeartbeats 1000000 in
/-- Every point over `K ⊗ A` of an affine group of finite type is defined over `E ⊗ A` for a
finite Galois subextension `E` of `K`. -/
theorem exists_levelMap_eq [IsGalois k K] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (x : Lie.AffinePoints G (K ⊗[k] A)) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧ IsGalois k E ∧
      ∃ x₀ : Lie.AffinePoints G (E ⊗[k] A), Lie.affineMap G (levelMap E) x₀ = x := by
  obtain ⟨t, ht⟩ := (AffineCoordinates.algebraFiniteType G).out
  obtain ⟨E, hfin, hgal, hE⟩ := exists_finiteGalois_subset_range (A := A)
    ((fun c => ((CocharacterDatum.coord x).hom c : K ⊗[k] A)) ''
      (t : Set (CocharacterDatum.coordAlgebra G))) (t.finite_toSet.image _)
  exact ⟨E, hfin, hgal, exists_levelMap_eq_of_coord_mem G E x
    (coord_mem_of_generators G x _ (t : Set _) ht fun c hc => hE _ ⟨c, hc, rfl⟩)⟩

theorem relativeExtend_eq_affineMap (E : IntermediateField k K)
    (x : G.affinePoints (CommAlgCat.of k E)) :
    GaloisPoint.relativeExtend k E K G x = Lie.affineMap G E.val x :=
  rfl

/-- Values `c σ` whose diagonal images are the coboundaries `g · σ(g)⁻¹` of a point over `K ⊗ A`
satisfy the cocycle identity. -/
theorem map_mul_of_includeLeft_eq (g : Lie.AffinePoints G (K ⊗[k] A))
    (c : (K ≃ₐ[k] K) → G.affinePoints (CommAlgCat.of k K))
    (hdiag : Function.Injective
      (Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)))
    (hc : ∀ σ, Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) (c σ) =
      g * (TensorGaloisPoint.conjugate k K A G σ g)⁻¹) (σ τ : K ≃ₐ[k] K) :
    c (σ * τ) = c σ * GaloisPoint.conjugate k K G σ (c τ) := by
  apply hdiag
  rw [map_mul, ← conjugate_affineMap_includeLeft, hc, hc, hc, map_mul, map_inv,
    TensorGaloisPoint.conjugate_mul]
  group

/-- If the point over `K ⊗ A` is defined over `E ⊗ A`, the cocycle is trivial on the fixing
subgroup of `E`. -/
theorem eq_one_of_mem_fixingSubgroup (g : Lie.AffinePoints G (K ⊗[k] A))
    (c : (K ≃ₐ[k] K) → G.affinePoints (CommAlgCat.of k K))
    (hdiag : Function.Injective
      (Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)))
    (hc : ∀ σ, Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) (c σ) =
      g * (TensorGaloisPoint.conjugate k K A G σ g)⁻¹)
    (E : IntermediateField k K) (g₀ : Lie.AffinePoints G (E ⊗[k] A))
    (hg₀ : Lie.affineMap G (levelMap E) g₀ = g) (σ : K ≃ₐ[k] K) (hσ : σ ∈ E.fixingSubgroup) :
    c σ = 1 := by
  apply hdiag
  rw [hc, map_one, ← hg₀, conjugate_levelMap_of_mem_fixingSubgroup G E σ hσ, mul_inv_cancel]

-- Matching the instances on `E ⊗ A` coming from the intermediate field is slow.
set_option maxHeartbeats 1000000 in
/-- The finite-level values of the cocycle are the coboundaries of the point over `E ⊗ A`. -/
theorem affineMap_includeLeft_value [IsGalois k K] [IsAffine G.X.left]
    (g : Lie.AffinePoints G (K ⊗[k] A))
    (c : (K ≃ₐ[k] K) → G.affinePoints (CommAlgCat.of k K))
    (hc : ∀ σ, Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) (c σ) =
      g * (TensorGaloisPoint.conjugate k K A G σ g)⁻¹)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * GaloisPoint.conjugate k K G σ (c τ))
    (E : IntermediateField k K) [Normal k E] (hE : ∀ σ ∈ E.fixingSubgroup, c σ = 1)
    (g₀ : Lie.AffinePoints G (E ⊗[k] A)) (hg₀ : Lie.affineMap G (levelMap E) g₀ = g)
    (σ₀ : E ≃ₐ[k] E) :
    Lie.affineMap G (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] A)
        (GaloisCocycleFiniteRecovery.value G c hcoc E hE σ₀) =
      g₀ * (TensorGaloisPoint.conjugate k E A G σ₀ g₀)⁻¹ := by
  obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[k] K, σ.restrictNormal E = σ₀ :=
    ⟨σ₀.liftNormal K, σ₀.restrict_liftNormal K⟩
  apply CocharacterDatum.affineMap_injective (levelMap (A := A) E) (levelMap_injective E)
  rw [affineMap_levelMap_includeLeft, map_mul, map_inv, affineMap_levelMap_conjugate, hg₀,
    ← hc σ, ← GaloisCocycleFiniteRecovery.extend_value G c hcoc E hE σ,
    relativeExtend_eq_affineMap]

end FiniteLevel

section Hasse

open NumberField

section Local

variable {F E A : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] [CommRing A] [Algebra F A] (D : GroupScheme (Spec (CommRingCat.of F)))

/-- If the values of a Galois cocycle of `E/F` become coboundaries of a point over `E ⊗ A`,
the cocycle is trivial over every field `K_v` receiving `A`. -/
theorem isTrivial_baseChange_ofValues {Kv : Type u} [Field Kv] [Algebra F Kv] [CharZero Kv]
    (b : (E ≃ₐ[F] E) → D.affinePoints (CommAlgCat.of F E))
    (hb : ∀ σ τ, b (σ * τ) = b σ * GaloisPoint.conjugate F E D σ (b τ))
    (g₀ : Lie.AffinePoints D (E ⊗[F] A))
    (hg₀ : ∀ σ, Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) (b σ) =
      g₀ * (TensorGaloisPoint.conjugate F E A D σ g₀)⁻¹)
    (π : A →ₐ[F] Kv) :
    ((GaloisCocycle.ofValues b hb).baseChangePullback (algebraBaseMap F Kv)).IsTrivial := by
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ :=
    CentralSimpleUnits.exists_finiteGalois_over_baseChange F Kv E
  apply GaloisCocycle.isTrivial_baseChange_of_scalarExtension (K := Kv) (M := M)
  let φ : E ⊗[F] A →ₐ[F] M := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom F E M)
    ((IsScalarTower.toAlgHom F Kv M).comp π) (fun _ _ => Commute.all _ _)
  let P := GaloisCocycle.scalarExtensionPointsEquiv (K := Kv) (M := M) D
  let w₀ : D.affinePoints (CommAlgCat.of F M) := Lie.affineMap D φ g₀
  refine ⟨P.symm w₀, ?_⟩
  apply GaloisCocycle.toFun_eq_of_value_eq _ (Cocycle.coboundary (P.symm w₀))
  intro σ
  apply P.injective
  rw [GaloisCocycle.value_coboundary, map_mul, map_inv]
  change _ = P (P.symm w₀) * (P (GaloisPoint.conjugate Kv M _ σ (P.symm w₀)))⁻¹
  rw [show P (GaloisPoint.conjugate Kv M _ σ (P.symm w₀)) =
      GaloisPoint.relativeConjugate F Kv M D σ (P (P.symm w₀)) from
      GaloisCocycle.scalarExtensionPointsEquiv_conjugate (P.symm w₀) σ,
    show P (P.symm w₀) = w₀ from P.apply_symm_apply w₀]
  change GaloisCocycle.scalarExtensionPointsEquiv D (GaloisCocycle.value
      (GaloisCocycle.scalarExtension (K := Kv) (M := M) (GaloisCocycle.ofValues b hb)) σ) = _
  rw [GaloisCocycle.value_scalarExtension, GaloisCocycle.value_ofValues]
  let σ₀ := (σ.restrictScalars F).restrictNormal E
  have hφ : φ.comp (TensorGaloisPoint.coefficientConjugate F E A σ₀) =
      (σ.restrictScalars F).toAlgHom.comp φ := by
    ext e
    · change φ (TensorGaloisPoint.coefficientConjugate F E A σ₀ (e ⊗ₜ 1)) =
        σ (φ (e ⊗ₜ 1))
      simp only [φ, TensorGaloisPoint.coefficientConjugate_tmul, Algebra.TensorProduct.lift_tmul,
        map_one, mul_one, IsScalarTower.toAlgHom_apply]
      exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) E e
    · change φ (TensorGaloisPoint.coefficientConjugate F E A σ₀ (1 ⊗ₜ e)) =
        σ (φ (1 ⊗ₜ e))
      simp only [φ, TensorGaloisPoint.coefficientConjugate_tmul, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
      exact (σ.commutes _).symm
  have hconj : Lie.affineMap D φ (TensorGaloisPoint.conjugate F E A D σ₀ g₀) =
      GaloisPoint.relativeConjugate F Kv M D σ w₀ := by
    change Lie.affineMap D φ
        (Lie.affineMap D (TensorGaloisPoint.coefficientConjugate F E A σ₀) g₀) =
      Lie.affineMap D (σ.restrictScalars F).toAlgHom (Lie.affineMap D φ g₀)
    rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, hφ]
  have hext : GaloisPoint.relativeExtend F E M D (b σ₀) =
      Lie.affineMap D φ
        (Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) (b σ₀)) := by
    rw [← Lie.affineMap_comp, Algebra.TensorProduct.lift_comp_includeLeft]
    rfl
  rw [hext, hg₀ σ₀, map_mul, map_inv, hconj]

/-- A Galois cocycle of `E/F` that is a coboundary yields a decomposition of a point over
`E ⊗ A` whose coboundary it is. -/
theorem exists_extend_of_coboundary [IsAffine D.X.left]
    (b : (E ≃ₐ[F] E) → D.affinePoints (CommAlgCat.of F E))
    (g₀ : Lie.AffinePoints D (E ⊗[F] A))
    (hg₀ : ∀ σ, Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) (b σ) =
      g₀ * (TensorGaloisPoint.conjugate F E A D σ g₀)⁻¹)
    (f : D.affinePoints (CommAlgCat.of F E))
    (hf : ∀ σ, b σ = f * (GaloisPoint.conjugate F E D σ f)⁻¹) :
    ∃ h : Lie.AffinePoints D A,
      g₀ = Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) f *
        TensorGaloisPoint.extend F E A D h := by
  have hfix : (Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) f)⁻¹ *
      g₀ ∈ TensorGaloisPoint.fixedSubgroup F E A D := by
    intro σ
    have h1 := hg₀ σ
    rw [hf σ, map_mul, map_inv, ← conjugate_affineMap_includeLeft] at h1
    change TensorGaloisPoint.conjugate F E A D σ
      ((Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) f)⁻¹ * g₀) = _
    rw [map_mul, map_inv]
    generalize TensorGaloisPoint.conjugate F E A D σ
      (Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) f) = B at h1 ⊢
    generalize TensorGaloisPoint.conjugate F E A D σ g₀ = C at h1 ⊢
    generalize Lie.affineMap D (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A) f = a
      at h1 ⊢
    calc B⁻¹ * C = B⁻¹ * ((g₀ * C⁻¹)⁻¹ * g₀) := by group
      _ = B⁻¹ * ((a * B⁻¹)⁻¹ * g₀) := by rw [h1]
      _ = a⁻¹ * g₀ := by group
  obtain ⟨h, hh⟩ := (TensorGaloisPoint.mem_range_extend_iff F E A D _).mpr hfix
  exact ⟨h, by rw [hh, mul_inv_cancel_left]⟩

end Local

-- The group points over `F̄ ⊗ 𝔸` and over `E ⊗ 𝔸` carry heavy instances.
set_option maxHeartbeats 1000000 in
/-- **Hasse principle over the geometric adeles.** For a simply connected group `D` over a
number field, a point `g` of `D` over `F̄ ⊗ 𝔸` whose Galois coboundaries `g · σ(g)⁻¹` all lie in
the diagonal `D(F̄)` is a product of a diagonal point and a point of `D(𝔸)`. -/
theorem exists_geometricDiagonal_mul_extend (F : Type) [Field F] [NumberField F]
    (D : GroupScheme (Spec (CommRingCat.of F))) (hD : IsSimplyConnected D) (g : OverAdeles F D)
    (hg : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) D σ g)⁻¹ ∈
        (geometricDiagonal F D).range) :
    ∃ (c : Lie.AffinePoints D (AlgebraicClosure F)) (h : Lie.AffinePoints D (Adeles F)),
      g = geometricDiagonal F D c *
        TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) D h := by
  classical
  let : IsAffineHom D.X.hom := hD.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let : LocallyOfFiniteType D.X.hom := by
    have := hD.isSemisimple.isConnectedReductive.smooth
    infer_instance
  have hdiag : Function.Injective (Lie.affineMap D (Algebra.TensorProduct.includeLeft :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F)) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))
  obtain ⟨E, hfin, hgal, g₀, hg₀⟩ := exists_levelMap_eq (A := Adeles F) D g
  choose c hc using fun σ => MonoidHom.mem_range.mp (hg σ)
  have hcoc := map_mul_of_includeLeft_eq D g c hdiag hc
  have hE := eq_one_of_mem_fixingSubgroup D g c hdiag hc E g₀ hg₀
  let b := GaloisCocycleFiniteRecovery.value D c hcoc E hE
  have hb := GaloisCocycleFiniteRecovery.value_mul D c hcoc E hE
  have hb₀ := affineMap_includeLeft_value D g c hc hcoc E hE g₀ hg₀
  have hloc : (GaloisCocycle.ofValues b hb).LocallyTrivial := by
    refine Cocycle.RealLocallyTrivial.locallyTrivial_of_isSimplyConnected (fun w _ => ?_) hD
    let : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
    exact isTrivial_baseChange_ofValues D b hb g₀ hb₀ (Kv := w.Completion)
      (adeleProjection F (.inl w))
  have htriv := numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
    numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel F D hD E
    (GaloisCocycle.ofValues b hb) hloc
  obtain ⟨f, hf⟩ := (GaloisCocycle.isTrivial_iff _).mp htriv
  obtain ⟨h, hh⟩ := exists_extend_of_coboundary D b g₀ hb₀ f fun σ₀ => by
    rw [← hf σ₀, GaloisCocycle.value_ofValues]
  refine ⟨Lie.affineMap D E.val f, h, ?_⟩
  rw [← hg₀, hh, map_mul, affineMap_levelMap_includeLeft, affineMap_levelMap_extend]
  rfl

end Hasse

end Langlands.Stabilization.Elliptic
