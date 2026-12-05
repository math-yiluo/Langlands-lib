import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.RestrictionMatrixBaseChange
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterAtPlaceProof
import Langlands.Global.FiniteAdelicGL.Determinant
import Langlands.Global.HeckeCharacterFiniteOrder
import Langlands.TraceFormula.GeneralLinearLocalOrbitalTransport
import Langlands.TraceFormula.GeneralLinearWeilTwistedEllipticRepresentatives
import Langlands.TraceFormula.GlobalizationTensor

/-!
# The adelic determinant weight of a cyclic norm character

See `CyclicKappaGlobalCharacter.md`.
-/

noncomputable section

open NumberField
open scoped TensorProduct

namespace Langlands.BaseChange

open Global AdelicFunctoriality

/-- A continuous finite-order character with values in `ℂˣ` has values in the unit circle. -/
def finiteOrderCircleCharacter {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℂˣ) {N : ℕ} (hN : 0 < N) (hχ : ∀ a, χ a ^ N = 1) : G →ₜ* Circle where
  toFun a := ⟨(χ a : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hχ]
    simp⟩
  map_one' := by
    apply Circle.coe_injective
    exact congrArg Units.val (map_one χ)
  map_mul' a b := by
    apply Circle.coe_injective
    exact congrArg Units.val (map_mul χ a b)
  continuous_toFun := (Units.continuous_val.comp χ.continuous).subtype_mk _

@[simp]
theorem toUnits_finiteOrderCircleCharacter {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℂˣ) {N : ℕ} (hN : 0 < N) (hχ : ∀ a, χ a ^ N = 1) (a : G) :
    Circle.toUnits (finiteOrderCircleCharacter χ hN hχ a) = χ a := Units.ext rfl

theorem circleToUnits_injective : Function.Injective Circle.toUnits := fun _ _ h =>
  Circle.coe_injective (congrArg Units.val h)

/-- A continuous finite-order complex character is trivial on a connected group. -/
theorem finiteOrderCharacter_eq_one_of_connectedSpace
    {G : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    (χ : G →ₜ* ℂˣ) {N : ℕ} (hN : 0 < N) (hχ : ∀ a, χ a ^ N = 1) (a : G) : χ a = 1 := by
  let : NeZero N := ⟨hN.ne'⟩
  let f : G →* rootsOfUnity N ℂ :=
    χ.toMonoidHom.codRestrict _ (fun x => (mem_rootsOfUnity N (χ x)).mpr (hχ x))
  have hf : Continuous f := χ.continuous.subtype_mk _
  exact congrArg Subtype.val
    (TraceFormula.apply_eq_one_of_connectedSpace f hf a)

/-- There is a norm-kernel Hecke character with the specified component at the field place. -/
theorem exists_normKernelCharacter_of_completion
    {K L F E : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (v : Global.FinitePlace K)
    (p : v.adicCompletion K ≃+* F) (e : v.adicCompletion K ⊗[K] L ≃+* E)
    (he : ∀ a, e (a ⊗ₜ[K] (1 : L)) = algebraMap F E (p a))
    (κ : Fˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F E) :
    ∃ η : HeckeCharacter K, η.HasNormKernel L ∧
      ∀ a, η.finiteComponent v a = Circle.toUnits (κ (Units.map p.toMonoidHom a)) := by
  let f := Units.mapEquiv p.toMulEquiv
  let g := Units.mapEquiv e.toMulEquiv
  let D := v.adicCompletion K ⊗[K] L
  let normD := Units.map (Algebra.norm (v.adicCompletion K) : D →* v.adicCompletion K)
  let κ' := Circle.toUnits.comp (κ.comp f.toMonoidHom)
  let := subsingleton_finitePlacesAbove_of_tensorField v e
  refine HeckeCharacter.cyclicNormKernelCharacterAtPlace K L v (fun _ _ => Subsingleton.elim _ _) κ' ?_
  have hcomm : (algebraMap F E).comp p.toRingHom =
      e.toRingHom.comp (algebraMap (v.adicCompletion K) D) :=
    RingHom.ext fun a => (he a).symm
  have hn (z : Dˣ) : f (normD z) = LocalClassField.normUnits F E (g z) := by
    apply Units.ext
    change p (Algebra.norm (v.adicCompletion K) z.val) = Algebra.norm F (e z.val)
    rw [Algebra.norm_eq_of_equiv_equiv p e hcomm, p.apply_symm_apply]
  ext a
  change Circle.toUnits (κ (f a)) = 1 ↔ a ∈ normD.range
  rw [← map_one Circle.toUnits, circleToUnits_injective.eq_iff]
  change f a ∈ κ.ker ↔ a ∈ normD.range
  rw [hκ]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨g.symm z, f.injective ?_⟩
    rw [hn, g.apply_symm_apply, hz]
  · rintro ⟨z, rfl⟩
    exact ⟨g z, (hn z).symm⟩

section Adelic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme TraceFormula AdelicGroupPoints
open Global.PositiveRealTorus
open scoped CategoryTheory.MonObj

universe u

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {d m n : ℕ}

local notation "GLG" => GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

local instance generalLinearIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private def adelicDeterminantClass : AdelicGroupPoints K GLG →ₜ* IdeleClasses K :=
  (ideleClassMap K).comp ((AdelicGL.determinant K n).comp
    (ContinuousMonoidHom.toContinuousMonoidHom
      (GeneralLinearGroupPoints.adelicHomeomorph K n)))

/-- On group-scheme points, compose the matrix determinant with the circle-valued class character. -/
def adelicClassDeterminantWeight (χ : IdeleClasses K →ₜ* Circle) :
    AdelicGroupPoints K GLG →ₜ* Circle :=
  χ.comp adelicDeterminantClass

theorem adelicClassDeterminantWeight_ofPlace (χ : IdeleClasses K →ₜ* Circle) (v : Global.FinitePlace K)
    (g : PlaceGroupPoints K GLG (.inr v)) :
    adelicClassDeterminantWeight χ (ofPlace K GLG (.inr v) g) =
      χ (finiteClassInclusion K v (GeneralLinear.determinant (localMatrixHomeomorph K n v g))) := by
  change χ (ideleClassMap K (AdelicGL.determinant K n
    (GeneralLinearGroupPoints.adelicHomeomorph K n (ofPlace K GLG (.inr v) g)))) = _
  rw [GlobalizationTensor.adelicHomeomorph_ofPlace]
  change χ (ideleClassMap K (AdelicGL.determinant K n (AdelicGL.ofFinite K n
    (FiniteAdelicGL.localInclusion K n v (localMatrixHomeomorph K n v g))))) = _
  rw [AdelicGL.determinant_ofFinite_localInclusion]
  rfl

/-- A Hecke character trivial on the norm image has order dividing the extension degree. -/
theorem normKernelCharacter_pow_eq_one {ξ : HeckeCharacter K} (hξ : ξ.HasNormKernel L)
    (b : Module.Basis (Fin d) K L) (a : IdeleClasses K) : ξ a ^ d = 1 := by
  have hn : ξ.IsTrivialOnNorm L := fun x => (hξ _).mpr ⟨x, rfl⟩
  have hd : Module.finrank K L = d := by simpa using Module.finrank_eq_card_basis b
  have h := DFunLike.congr_fun (hn.pow_finrank_eq_one L) a
  rw [hd] at h
  simpa only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun,
    Pi.one_apply] using h

/-- The determinant weight of a finite-order class character is trivial on the subgroup
generated by the positive real points and the principal rational points. -/
theorem adelicClassDeterminantWeight_eq_one_of_positiveRational
    {N : ℕ} (hN : 0 < N) {ξ : HeckeCharacter K} (hξ : ∀ a, ξ a ^ N = 1)
    (χ : IdeleClasses K →ₜ* Circle) (hχ : ∀ a, Circle.toUnits (χ a) = ξ a)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLG)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (g : AdelicGroupPoints K GLG) (hg : g ∈ positiveRationalSubgroup K GLG T i) :
    adelicClassDeterminantWeight χ g = 1 := by
  have hker : positiveRationalSubgroup K GLG T i ≤
      (adelicClassDeterminantWeight χ).toMonoidHom.ker := by
    apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      have : ConnectedSpace (intrinsicSubgroup K T) := connectedSpace_intrinsicSubgroup GLG T i hi I e
      let f := ξ.comp (adelicDeterminantClass.comp (positivePointMap K GLG T i))
      have hf : ∀ a, f a ^ N = 1 := fun a => hξ _
      change adelicClassDeterminantWeight χ (positivePointMap K GLG T i ⟨x, hx⟩) = 1
      apply circleToUnits_injective
      change Circle.toUnits (χ (adelicDeterminantClass (positivePointMap K GLG T i ⟨x, hx⟩))) =
        Circle.toUnits 1
      rw [hχ, map_one]
      exact finiteOrderCharacter_eq_one_of_connectedSpace f hN hf ⟨x, hx⟩
    · rintro _ ⟨q, rfl⟩
      change χ (ideleClassMap K (AdelicGL.determinant K n
        (GeneralLinearGroupPoints.adelicHomeomorph K n (rational K GLG q)))) = 1
      rw [GeneralLinearGroupPoints.adelicHomeomorph_rational]
      change χ (ideleClassMap K (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map
        (algebraMap K (Adeles K)) (GeneralLinearGroupPoints.rationalEquiv K n q)))) = 1
      rw [Matrix.GeneralLinearGroup.map_det]
      change χ (ideleClassMap K (diagonalUnits K
        (Matrix.GeneralLinearGroup.det (GeneralLinearGroupPoints.rationalEquiv K n q)))) = 1
      rw [ideleClassMap_diagonalUnits, map_one]
  exact hker hg

/-- The determinant weight of a norm-kernel character is trivial on the adelic centralizer
of a regular restricted rational matrix. -/
theorem adelicClassDeterminantWeight_eq_one_of_commute
    {ξ : HeckeCharacter K} (hξ : ξ.HasNormKernel L) (χ : IdeleClasses K →ₜ* Circle)
    (hχ : ∀ a, Circle.toUnits (χ a) = ξ a)
    (b : Module.Basis (Fin d) K L) (t : GeneralLinear m L)
    (ht : JacquetLanglands.IsRegularSemisimple (restrictionEmbedding b m t))
    (g : AdelicGroupPoints K (GeneralLinear.groupScheme (Fin (m * d)) (CommRingCat.of K)))
    (hg : Commute g (rational K _
      ((GeneralLinearGroupPoints.rationalEquiv K (m * d)).symm (restrictionEmbedding b m t)))) :
    adelicClassDeterminantWeight χ g = 1 := by
  let A := GeneralLinearGroupPoints.adelicHomeomorph K (m * d)
  have hg' := hg.map A.toMonoidHom
  change Commute (A g) (A (rational K _
    ((GeneralLinearGroupPoints.rationalEquiv K (m * d)).symm (restrictionEmbedding b m t)))) at hg'
  rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, MulEquiv.apply_symm_apply] at hg'
  obtain ⟨z, hz⟩ := exists_ideleNorm_eq_det_of_commute_restriction b t ht (A g) hg'
  apply circleToUnits_injective
  change Circle.toUnits (χ (ideleClassMap K (AdelicGL.determinant K (m * d) (A g)))) =
    Circle.toUnits 1
  rw [hχ, map_one, ← hz]
  exact (hξ _).mpr ⟨ideleClassMap L z, rfl⟩

end Adelic

end Langlands.BaseChange
