import Langlands.Stabilization.Elliptic.SL2.Determinant
import Langlands.Endoscopy.EllipticSL2.ConjugacyProof
import Langlands.ClassFieldTheory.Global.QuadraticNormBaseChange
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.Global.NumberFieldAdeleTensorNorm
import Langlands.Stabilization.Elliptic.SL2.AdelicTraceProof

/-! # Determinant labels of rational and adelic classes of SL₂ -/

noncomputable section

open scoped MatrixGroups CategoryTheory.MonObj TensorProduct
open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Langlands.Endoscopy.EllipticSL2 Langlands.Global Langlands.GroupScheme
open Langlands.ClassFieldTheory.Global

namespace Langlands.Stabilization.Elliptic.SL2

set_option autoImplicit false

universe u

section Classes

variable {G H Q : Type*} [Group G] [Group H]

private theorem isConj_mulEquiv (e : G ≃* H) (x y : G) : IsConj (e x) (e y) ↔ IsConj x y :=
  ⟨fun h => by simpa using e.symm.toMonoidHom.map_isConj h, fun h => e.toMonoidHom.map_isConj h⟩

private theorem mk_apply_eq (φ : G →* H) {w : ConjClasses H}
    (c : {c : ConjClasses G // ConjClasses.map φ c = w}) (x : G)
    (hx : ConjClasses.mk x = c.val) : ConjClasses.mk (φ x) = w := by
  rw [← c.property, ← hx]
  rfl

/-- A labelling of the elements of a fibre that separates conjugacy classes and is
surjective descends to a bijection on the conjugacy classes in the fibre. -/
theorem exists_classesEquiv (φ : G →* H) (w : ConjClasses H) (ℓ : G → Q)
    (hℓ : ∀ x y, ConjClasses.mk (φ x) = w → ConjClasses.mk (φ y) = w →
      (ℓ x = ℓ y ↔ IsConj x y))
    (hs : ∀ q, ∃ x, ConjClasses.mk (φ x) = w ∧ ℓ x = q) :
    ∃ e : {c : ConjClasses G // ConjClasses.map φ c = w} ≃ Q,
      ∀ c x, ConjClasses.mk x = c.val → e c = ℓ x := by
  have hw : ∀ c : {c : ConjClasses G // ConjClasses.map φ c = w}, ∀ x,
      ConjClasses.mk x = c.val → ConjClasses.mk (φ x) = w := by
    intro c x hx
    rw [← c.property, ← hx]
    rfl
  let f : {c : ConjClasses G // ConjClasses.map φ c = w} → Q := fun c =>
    ℓ c.val.exists_rep.choose
  have hf : ∀ c x, ConjClasses.mk x = c.val → f c = ℓ x := by
    intro c x hx
    have h0 := c.val.exists_rep.choose_spec
    refine (hℓ _ _ (hw c _ h0) (hw c x hx)).mpr ?_
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (h0.trans hx.symm)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro c c' h
    have h0 := c.val.exists_rep.choose_spec
    have h0' := c'.val.exists_rep.choose_spec
    have hc := (hℓ _ _ (hw c _ h0) (hw c' _ h0')).mp h
    apply Subtype.ext
    rw [← h0, ← h0']
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr hc
  · intro q
    obtain ⟨x, hx, rfl⟩ := hs q
    exact ⟨⟨ConjClasses.mk x, hx⟩, hf _ x rfl⟩

end Classes

section Matrices

private theorem toGL_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : SL(2, R)) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map f x) =
      Matrix.GeneralLinearGroup.map f (Matrix.SpecialLinearGroup.toGL x) := by
  ext i j
  rfl

theorem transports_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {x y : SL(2, R)} {g : Matrix.GeneralLinearGroup (Fin 2) R} (h : Transports x y g) :
    Transports (Matrix.SpecialLinearGroup.map f x) (Matrix.SpecialLinearGroup.map f y)
      (Matrix.GeneralLinearGroup.map f g) := by
  unfold Transports at *
  rw [toGL_map, toGL_map, ← map_inv, ← map_mul, ← map_mul, h]

end Matrices

section Sections

variable {F : Type u} [Field F]

private theorem isIso_toUnit_base :
    IsIso (toUnit ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F F)))) := by
  have h : IsIso (toUnit ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F F)))).left := by
    rw [show ∀ X : Over (Spec (CommRingCat.of F)), (toUnit X).left = X.hom
      from fun X => by simp]
    change IsIso (Spec.map (𝟙 (CommRingCat.of F)))
    rw [Spec.map_id]
    infer_instance
  exact (isIso_iff_of_reflects_iso _ (Over.forget _)).mp h

/-- Rational sections are the points of the base test scheme. -/
def sectionEquiv (G : GroupScheme (Spec (CommRingCat.of F))) :
    SectionPoints F G ≃* G.affinePoints (CommAlgCat.of F F) :=
  haveI := isIso_toUnit_base (F := F)
  MulEquiv.ofBijective (extendSection F G F)
    ⟨fun x y h => (cancel_epi _).mp h, fun y => ⟨inv (toUnit _) ≫ y, by
      change toUnit _ ≫ inv (toUnit _) ≫ y = y
      rw [IsIso.hom_inv_id_assoc]⟩⟩

theorem sectionEquiv_apply (G : GroupScheme (Spec (CommRingCat.of F))) (x : SectionPoints F G) :
    sectionEquiv G x = extendSection F G F x := rfl

theorem extendSection_eq (G : GroupScheme (Spec (CommRingCat.of F)))
    (A : Type u) [CommRing A] [Algebra F A] (x : SectionPoints F G) :
    extendSection F G A x =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) (extendSection F G F x) := by
  change toUnit _ ≫ x = (algSpec _).map _ ≫ toUnit _ ≫ x
  rw [comp_toUnit_assoc]

theorem coordinates_map {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (y : (group F).affinePoints (CommAlgCat.of F A)) :
    coordinates F B ((group F).affinePointMap (CommAlgCat.ofHom f) y) =
      Matrix.SpecialLinearGroup.map f.toRingHom (coordinates F A y) := by
  have h := Corepresented.affinePointsEquiv_naturality
    (SpecialLinear.functor (Fin 2) (CommRingCat.of F))
    (SpecialLinear.corepresentableBy (Fin 2) (CommRingCat.of F)) (CommAlgCat.ofHom f) y
  rw [affinePointMap_apply]
  exact h

/-- Matrix coordinates of rational sections. -/
def rationalCoordinates : SectionPoints F (group F) ≃* SL(2, F) :=
  (sectionEquiv (group F)).trans (coordinates F F)

theorem rationalCoordinates_apply (x : SectionPoints F (group F)) :
    rationalCoordinates x = coordinates F F (extendSection F (group F) F x) := rfl

theorem coordinates_extendSection (A : Type u) [CommRing A] [Algebra F A]
    (x : SectionPoints F (group F)) :
    coordinates F A (extendSection F (group F) A x) =
      Matrix.SpecialLinearGroup.map (algebraMap F A) (rationalCoordinates x) := by
  rw [extendSection_eq, coordinates_map]
  rfl

end Sections

section Norms

/-- Isomorphic algebras have the same unit norm subgroup. -/
private theorem range_unitsMap_norm_algEquiv {R S T : Type*} [CommRing R] [Ring S] [Ring T]
    [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) :
    (Units.map (Algebra.norm R (S := S))).range = (Units.map (Algebra.norm R (S := T))).range := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Units.map e.toMonoidHom z, Units.ext (Algebra.norm_eq_of_algEquiv e (z : S))⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Units.map e.symm.toMonoidHom z, Units.ext (Algebra.norm_eq_of_algEquiv e.symm (z : T))⟩

private theorem range_quadraticNorm_congr {R : Type*} [CommRing R] (a : R) {b b' : R} (h : b = b') :
    (Units.map (Algebra.norm R (S := QuadraticAlgebra R a b))).range =
      (Units.map (Algebra.norm R (S := QuadraticAlgebra R a b'))).range := by
  subst h
  rfl

end Norms

section Arithmetic

variable {F : Type u} [Field F] [NumberField F]

/-- The tensor norm from `E ⊗ 𝔸` is the norm of the quadratic algebra over the adeles. -/
theorem range_tensorNormUnits (d : F) :
    (Langlands.Algebra.tensorNormUnits F (Extension d) (Adeles F)).range =
      (Units.map (Algebra.norm (Adeles F) (S := Extension (diagonal F d)))).range := by
  have h1 : (Langlands.Algebra.tensorNormUnits F (Extension d) (Adeles F)).range =
      (Units.map (Algebra.norm (Adeles F) (S := Adeles F ⊗[F] Extension d))).range := by
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Units.map (Algebra.TensorProduct.comm F (Extension d) (Adeles F)).toMonoidHom z,
        Units.ext rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨Units.map (Algebra.TensorProduct.comm F (Extension d) (Adeles F)).symm.toMonoidHom z,
        Units.ext ?_⟩
      change Algebra.norm (Adeles F) (Algebra.TensorProduct.comm F (Extension d) (Adeles F)
        ((Algebra.TensorProduct.comm F (Extension d) (Adeles F)).symm
          (z : Adeles F ⊗[F] Extension d))) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl
  rw [h1, range_unitsMap_norm_algEquiv (quadraticBaseChange (R := Adeles F) d)]
  exact range_quadraticNorm_congr _ (map_zero _)

variable (d : F) [Fact (¬ IsSquare d)]

/-- The idelic label as a homomorphism. -/
def ideleLabelHom : (Adeles F)ˣ →* IdeleLabels d :=
  letI := NumberField.of_module_finite F (Extension d)
  (QuotientGroup.mk' _).comp Artin.nyllIdeleEquiv.symm.toMonoidHom

theorem ideleLabelHom_apply (t : (Adeles F)ˣ) : ideleLabelHom d t = ideleLabel d t := rfl

/-- The idelic label is trivial exactly on adelic quadratic norms. -/
theorem ideleLabel_eq_one_iff (t : (Adeles F)ˣ) :
    ideleLabel d t = 1 ↔
      t ∈ (Units.map (Algebra.norm (Adeles F) (S := Extension (diagonal F d)))).range := by
  let _ := NumberField.of_module_finite F (Extension d)
  rw [← range_tensorNormUnits]
  unfold ideleLabel
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Units.map (numberFieldAdeleTensorEquiv F (Extension d)).symm.toMonoidHom
      (Artin.nyllIdeleEquiv a), ?_⟩
    rw [numberFieldAdeleTensorNormUnits_eq]
    have hc : Units.map (numberFieldAdeleTensorEquiv F (Extension d)).toMonoidHom
        (Units.map (numberFieldAdeleTensorEquiv F (Extension d)).symm.toMonoidHom
          (Artin.nyllIdeleEquiv a)) = Artin.nyllIdeleEquiv a :=
      Units.ext ((numberFieldAdeleTensorEquiv F (Extension d)).apply_symm_apply _)
    rw [hc, ← Artin.equivAdeleRingUnits_norm, ha]
    exact MulEquiv.apply_symm_apply _ _
  · rintro ⟨z, rfl⟩
    refine ⟨Artin.nyllIdeleEquiv.symm
      (Units.map (numberFieldAdeleTensorEquiv F (Extension d)).toMonoidHom z), ?_⟩
    apply Artin.nyllIdeleEquiv.injective
    rw [Artin.equivAdeleRingUnits_norm, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      numberFieldAdeleTensorNormUnits_eq]

/-- Principal idèles carry the idelic label of their rational norm class. -/
theorem ideleLabel_diagonalUnits (k : Fˣ) :
    ideleLabel d (diagonalUnits F k) = toIdeles d (QuotientGroup.mk k) := by
  let _ := NumberField.of_module_finite F (Extension d)
  unfold ideleLabel toIdeles
  rw [← Artin.nyllIdeleEquiv_principalIdele, MulEquiv.symm_apply_apply]
  rfl

theorem ideleLabel_mul_self (t : (Adeles F)ˣ) : ideleLabel d (t * t) = 1 := by
  rw [ideleLabel_eq_one_iff]
  refine ⟨Units.map (algebraMap (Adeles F) (Extension (diagonal F d))).toMonoidHom t,
    Units.ext ?_⟩
  change Algebra.norm (Adeles F) (algebraMap (Adeles F) (Extension (diagonal F d)) (t : Adeles F)) =
    (t : Adeles F) * t
  rw [Algebra.norm_algebraMap_of_basis (QuadraticAlgebra.basis _ _), Fintype.card_fin, pow_two]

/-- Idelic labels have order dividing two. -/
theorem ideleLabel_inv (t : (Adeles F)ˣ) : ideleLabel d t⁻¹ = ideleLabel d t := by
  have h : ideleLabelHom d t * ideleLabelHom d t = 1 := by
    rw [← map_mul]
    exact ideleLabel_mul_self d t
  change ideleLabelHom d t⁻¹ = ideleLabelHom d t
  rw [map_inv]
  exact inv_eq_of_mul_eq_one_right h

theorem toIdeles_injective : Function.Injective (toIdeles d) := by
  let _ := NumberField.of_module_finite F (Extension d)
  intro p q h
  exact (principalQuadraticNormClassEquiv F (Extension d)).injective (Subtype.ext h)

theorem hasPrincipal_iff (q : IdeleLabels d) :
    letI := NumberField.of_module_finite F (Extension d)
    HasPrincipalNormClassRepresentative F (Extension d) q ↔
      ∃ p : FieldLabels d, toIdeles d p = q := by
  let _ := NumberField.of_module_finite F (Extension d)
  constructor
  · intro h
    refine ⟨(principalQuadraticNormClassEquiv F (Extension d)).symm ⟨q, h⟩, ?_⟩
    change ((principalQuadraticNormClassEquiv F (Extension d))
      ((principalQuadraticNormClassEquiv F (Extension d)).symm ⟨q, h⟩)).val = q
    rw [Equiv.apply_symm_apply]
  · rintro ⟨p, rfl⟩
    exact (principalQuadraticNormClassEquiv F (Extension d) p).property

theorem sign_cases (q : IdeleLabels d) :
    letI := NumberField.of_module_finite F (Extension d)
    (HasPrincipalNormClassRepresentative F (Extension d) q → sign d q = 1) ∧
      (¬ HasPrincipalNormClassRepresentative F (Extension d) q → sign d q = -1) := by
  classical
  let _ := NumberField.of_module_finite F (Extension d)
  have hav : (1 + sign d q) / 2 =
      if HasPrincipalNormClassRepresentative F (Extension d) q then 1 else 0 :=
    quadraticIdeleNormClassSign_average F (Extension d) q
  constructor
  · intro hp
    rw [ite_eq_left hp] at hav
    linear_combination 2 * hav
  · intro hp
    rw [ite_eq_right hp] at hav
    linear_combination 2 * hav

theorem sign_eq_one_of_exists (q : IdeleLabels d) (h : ∃ p : FieldLabels d, toIdeles d p = q) :
    sign d q = 1 :=
  (sign_cases d q).1 ((hasPrincipal_iff d q).mpr h)

theorem sign_eq_neg_one_of_not_exists (q : IdeleLabels d)
    (h : ¬ ∃ p : FieldLabels d, toIdeles d p = q) : sign d q = -1 :=
  (sign_cases d q).2 (fun hp => h ((hasPrincipal_iff d q).mp hp))

theorem sign_eq_one_iff (q : IdeleLabels d) :
    sign d q = 1 ↔ ∃ p : FieldLabels d, toIdeles d p = q := by
  refine ⟨fun h => ?_, sign_eq_one_of_exists d q⟩
  by_contra hn
  have h' := sign_eq_neg_one_of_not_exists d q hn
  rw [h] at h'
  norm_num at h'

theorem exists_sign_eq_neg_one : ∃ q : IdeleLabels d, sign d q = -1 := by
  let _ := NumberField.of_module_finite F (Extension d)
  have hcard : Nat.card (Extension d ≃ₐ[F] Extension d) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have : Finite (Extension d ≃ₐ[F] Extension d) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have : Nontrivial (Extension d ≃ₐ[F] Extension d) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Extension d ≃ₐ[F] Extension d)
  obtain ⟨a, ha⟩ := quadraticIdeleNormObstruction_surjective F (Extension d) σ
  refine ⟨QuotientGroup.mk a, (sign_cases d _).2 ?_⟩
  rw [hasPrincipalNormClassRepresentative_mk_iff, ← quadraticIdeleNormObstruction_eq_one_iff, ha]
  exact hσ

/-- Adelic norm classes inject into the idelic labels. -/
def normClassMap :
    (Adeles F)ˣ ⧸ (Units.map (Algebra.norm (Adeles F) (S := Extension (diagonal F d)))).range →*
      IdeleLabels d :=
  QuotientGroup.lift _ (ideleLabelHom d)
    (fun t ht => MonoidHom.mem_ker.mpr ((ideleLabel_eq_one_iff d t).mpr ht))

theorem normClassMap_mk (t : (Adeles F)ˣ) :
    normClassMap d (QuotientGroup.mk t) = ideleLabel d t := rfl

theorem normClassMap_injective : Function.Injective (normClassMap d) := by
  intro p q h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  rw [normClassMap_mk, normClassMap_mk] at h
  refine QuotientGroup.eq_iff_div_mem.mpr ((ideleLabel_eq_one_iff d _).mp ?_)
  change ideleLabelHom d (a / b) = 1
  rw [map_div, div_eq_one]
  exact h

theorem normClassMap_surjective : Function.Surjective (normClassMap d) := by
  let _ := NumberField.of_module_finite F (Extension d)
  intro q
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨QuotientGroup.mk (Artin.nyllIdeleEquiv s), ?_⟩
  rw [normClassMap_mk]
  unfold ideleLabel
  rw [MulEquiv.symm_apply_apply]

end Arithmetic

section Fibres

variable {F : Type u} [Field F] [NumberField F] {d : F} [Fact (¬ IsSquare d)]

/-- A rational section lies in the geometric class of the torus element exactly when
its trace is the trace of that element. -/
theorem rational_fibre_iff (z : Torus d) (hz : z.val.val.im ≠ 0)
    (x : SectionPoints F (group F)) :
    ConjClasses.mk (extendSection F (group F) (AlgebraicClosure F) x) = geometric z ↔
      (rationalCoordinates x).val.trace = (embed d z).val.trace := by
  rw [geometric, ConjClasses.mk_eq_mk_iff_isConj,
    ← isConj_mulEquiv (coordinates F (AlgebraicClosure F)), MulEquiv.apply_symm_apply,
    coordinates_extendSection, isConj_comm]
  exact (conjugacy.{u, u} F d z hz).1 (AlgebraicClosure F) (rationalCoordinates x)

omit [Fact (¬ IsSquare d)] in
private theorem map_includeRight_map (m : SL(2, F)) :
    Matrix.SpecialLinearGroup.map
        (Algebra.TensorProduct.includeRight :
          AlgebraicClosure F →ₐ[F] GeometricAdeles F).toRingHom
        (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) m) =
      Matrix.SpecialLinearGroup.map (algebraMap (Adeles F) (GeometricAdeles F))
        (Matrix.SpecialLinearGroup.map (diagonal F) m) := by
  ext i j
  change (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F)
      (algebraMap F (AlgebraicClosure F) ((m : Matrix (Fin 2) (Fin 2) F) i j)) =
    algebraMap (Adeles F) (GeometricAdeles F)
      (algebraMap F (Adeles F) ((m : Matrix (Fin 2) (Fin 2) F) i j))
  rw [AlgHom.commutes]
  exact IsScalarTower.algebraMap_apply F (Adeles F) (GeometricAdeles F) _

/-- An adelic point lies in the adelic geometric class of the torus element exactly when
its trace is the trace of the diagonal image of that element. -/
theorem adelic_fibre_iff (hA : AdelicTraceStatement.{u}) (z : Torus d) (hz : z.val.val.im ≠ 0)
    (x : AdelicGroupPoints F (group F)) :
    ConjClasses.mk ((group F).affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)) x) =
        fromClosure F (group F) (geometric z) ↔
      (coordinates F (Adeles F) x).val.trace =
        (Matrix.SpecialLinearGroup.map (diagonal F) (embed d z)).val.trace := by
  change _ = ConjClasses.mk ((group F).affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F))
      ((coordinates F (AlgebraicClosure F)).symm
        (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) (embed d z)))) ↔ _
  rw [ConjClasses.mk_eq_mk_iff_isConj, ← isConj_mulEquiv (coordinates F (GeometricAdeles F)),
    coordinates_map, coordinates_map, MulEquiv.apply_symm_apply, map_includeRight_map,
    isConj_comm]
  exact (hA F d z hz).1 (coordinates F (Adeles F) x)

end Fibres

section Labels

variable {F : Type u} [Field F] [NumberField F] {d : F} [Fact (¬ IsSquare d)]

/-- Labels exist: the rational and adelic classifications. -/
theorem labels_nonempty (hA : AdelicTraceStatement.{u}) (z : Torus d) (hz : z.val.val.im ≠ 0) :
    Nonempty (Labels z) := by
  classical
  obtain ⟨-, hR2, ⟨labR, hRs, hRspec, hRsep⟩, -⟩ := conjugacy.{u, u} F d z hz
  obtain ⟨ℓR, hℓR⟩ : ∃ ℓR : SectionPoints F (group F) → FieldLabels d,
      ∀ x (h : (rationalCoordinates x).val.trace = (embed d z).val.trace),
        ℓR x = labR ⟨rationalCoordinates x, h⟩ :=
    ⟨fun x => if h : (rationalCoordinates x).val.trace = (embed d z).val.trace then
      labR ⟨rationalCoordinates x, h⟩ else 1, fun x h => dite_eq_left h⟩
  obtain ⟨eR, heR⟩ := exists_classesEquiv (extendSection F (group F) (AlgebraicClosure F))
    (geometric z) ℓR
    (fun x y hx hy => by
      rw [rational_fibre_iff z hz] at hx hy
      rw [hℓR x hx, hℓR y hy]
      exact (hRsep _ _).trans (isConj_mulEquiv rationalCoordinates x y))
    (fun q => by
      obtain ⟨δ, rfl⟩ := hRs q
      have h : (rationalCoordinates (rationalCoordinates.symm δ.val)).val.trace =
          (embed d z).val.trace := by
        rw [MulEquiv.apply_symm_apply]
        exact δ.property
      refine ⟨rationalCoordinates.symm δ.val, (rational_fibre_iff z hz _).mpr h, ?_⟩
      rw [hℓR _ h]
      congr 1
      exact Subtype.ext (MulEquiv.apply_symm_apply _ _))
  obtain ⟨-, hA2, labA, hAs, hAspec, hAsep⟩ := hA F d z hz
  obtain ⟨ℓA, hℓA⟩ : ∃ ℓA : AdelicGroupPoints F (group F) → IdeleLabels d,
      ∀ x (h : (coordinates F (Adeles F) x).val.trace =
        (Matrix.SpecialLinearGroup.map (diagonal F) (embed d z)).val.trace),
        ℓA x = normClassMap d (labA ⟨coordinates F (Adeles F) x, h⟩) :=
    ⟨fun x => if h : (coordinates F (Adeles F) x).val.trace =
        (Matrix.SpecialLinearGroup.map (diagonal F) (embed d z)).val.trace then
      normClassMap d (labA ⟨coordinates F (Adeles F) x, h⟩) else 1, fun x h => dite_eq_left h⟩
  obtain ⟨eA, heA⟩ := exists_classesEquiv ((group F).affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)))
    (fromClosure F (group F) (geometric z)) ℓA
    (fun x y hx hy => by
      rw [adelic_fibre_iff hA z hz] at hx hy
      rw [hℓA x hx, hℓA y hy, (normClassMap_injective d).eq_iff]
      exact (hAsep _ _).trans (isConj_mulEquiv (coordinates F (Adeles F)) x y))
    (fun q => by
      obtain ⟨p, rfl⟩ := normClassMap_surjective d q
      obtain ⟨δ, rfl⟩ := hAs p
      have h : (coordinates F (Adeles F) ((coordinates F (Adeles F)).symm δ.val)).val.trace =
          (Matrix.SpecialLinearGroup.map (diagonal F) (embed d z)).val.trace := by
        rw [MulEquiv.apply_symm_apply]
        exact δ.property
      refine ⟨(coordinates F (Adeles F)).symm δ.val, (adelic_fibre_iff hA z hz _).mpr h, ?_⟩
      rw [hℓA _ h]
      congr 2
      exact Subtype.ext (MulEquiv.apply_symm_apply _ _))
  refine ⟨{ rational := eR, adelic := eA, rational_spec := ?_, adelic_spec := ?_ }⟩
  · intro c x hx
    have hfib : (rationalCoordinates x).val.trace = (embed d z).val.trace :=
      (rational_fibre_iff z hz x).mp
        (mk_apply_eq (extendSection F (group F) (AlgebraicClosure F)) c x hx)
    show (∃ g, Transports (embed d z) (rationalCoordinates x) g) ∧
      ∀ g, Transports (embed d z) (rationalCoordinates x) g →
        eR c = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)
    refine ⟨(hR2 _).mp hfib, fun g hg => ?_⟩
    rw [heR c x hx, hℓR x hfib]
    exact hRspec ⟨rationalCoordinates x, hfib⟩ g hg
  · intro c x hx
    have hfib := (adelic_fibre_iff hA z hz x).mp
      (mk_apply_eq ((group F).affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F))) c x hx)
    show (∃ g, Transports (Matrix.SpecialLinearGroup.map (diagonal F) (embed d z))
        (coordinates F (Adeles F) x) g) ∧
      ∀ g, Transports (Matrix.SpecialLinearGroup.map (diagonal F) (embed d z))
        (coordinates F (Adeles F) x) g → eA c = ideleLabel d (Matrix.GeneralLinearGroup.det g)
    refine ⟨(hA2 _).mp hfib, fun g hg => ?_⟩
    rw [heA c x hx, hℓA x hfib, hAspec ⟨coordinates F (Adeles F) x, hfib⟩ g hg]
    rfl

/-- Labels are unique: both are determinants of transporters. -/
theorem labels_subsingleton (z : Torus d) : Subsingleton (Labels z) := by
  constructor
  intro L1 L2
  have hr : L1.rational = L2.rational := by
    ext c
    obtain ⟨x, hx⟩ := c.val.exists_rep
    obtain ⟨⟨g, hg⟩, h1⟩ := L1.rational_spec c x hx
    exact (h1 g hg).trans ((L2.rational_spec c x hx).2 g hg).symm
  have ha : L1.adelic = L2.adelic := by
    ext c
    obtain ⟨x, hx⟩ := c.val.exists_rep
    obtain ⟨⟨g, hg⟩, h1⟩ := L1.adelic_spec c x hx
    exact (h1 g hg).trans ((L2.adelic_spec c x hx).2 g hg).symm
  cases L1
  cases L2
  simp only at hr ha
  subst hr
  subst ha
  rfl

/-- Localization is compatible with the labels. -/
theorem adelic_localize {z : Torus d} (L : Labels z)
    (c : RationalClasses F (group F) (geometric z)) :
    L.adelic (localize F (group F) (geometric z) c) = toIdeles d (L.rational c) := by
  obtain ⟨x, hx⟩ := c.val.exists_rep
  obtain ⟨⟨g, hg⟩, hr⟩ := L.rational_spec c x hx
  have hloc : ConjClasses.mk (extendSection F (group F) (Adeles F) x) =
      (localize F (group F) (geometric z) c).val := by
    show _ = ConjClasses.map (extendSection F (group F) (Adeles F)) c.val
    rw [← hx]
    rfl
  have hy : coordinates F (Adeles F) (extendSection F (group F) (Adeles F) x) =
      Matrix.SpecialLinearGroup.map (diagonal F)
        (coordinates F F (extendSection F (group F) F x)) :=
    coordinates_extendSection (Adeles F) x
  have ht := transports_map (diagonal F) hg
  rw [← hy] at ht
  rw [(L.adelic_spec _ _ hloc).2 _ ht, hr g hg, Matrix.GeneralLinearGroup.map_det]
  exact ideleLabel_diagonalUnits d (Matrix.GeneralLinearGroup.det g)

theorem localize_injective {z : Torus d} (L : Labels z) :
    Function.Injective (localize F (group F) (geometric z)) := by
  intro c c' h
  have h' := congrArg L.adelic h
  rw [adelic_localize L, adelic_localize L] at h'
  exact L.rational.injective (toIdeles_injective d h')

theorem labels_props {z : Torus d} (L : Labels z) :
    (∀ c, L.adelic (localize F (group F) (geometric z) c) = toIdeles d (L.rational c)) ∧
    (∀ a, sign d (L.adelic a) = 1 ↔ ∃! c, localize F (group F) (geometric z) c = a) ∧
    (∃ a, sign d (L.adelic a) = -1) ∧
    ∀ a, (1 + sign d (L.adelic a)) / 2 =
      (Set.range (localize F (group F) (geometric z))).indicator (fun _ => (1 : ℂ)) a := by
  have hinj := localize_injective L
  have hmem : ∀ a, (∃ p, toIdeles d p = L.adelic a) ↔
      a ∈ Set.range (localize F (group F) (geometric z)) := by
    intro a
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨L.rational.symm p, L.adelic.injective ?_⟩
      rw [adelic_localize L, Equiv.apply_symm_apply, hp]
    · rintro ⟨c, rfl⟩
      exact ⟨L.rational c, (adelic_localize L c).symm⟩
  refine ⟨adelic_localize L, fun a => ?_, ?_, fun a => ?_⟩
  · rw [sign_eq_one_iff, hmem]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, hc, fun c' hc' => hinj (hc'.trans hc.symm)⟩
    · rintro ⟨c, hc, -⟩
      exact ⟨c, hc⟩
  · obtain ⟨q, hq⟩ := exists_sign_eq_neg_one d
    exact ⟨L.adelic.symm q, by rw [Equiv.apply_symm_apply]; exact hq⟩
  · by_cases ha : a ∈ Set.range (localize F (group F) (geometric z))
    · rw [Set.indicator_of_mem ha, sign_eq_one_of_exists d _ ((hmem a).mpr ha)]
      norm_num
    · rw [Set.indicator_of_notMem ha,
        sign_eq_neg_one_of_not_exists d _ (fun h => ha ((hmem a).mp h))]
      norm_num

end Labels

/-- The determinant classification, given the adelic trace-fibre classification. -/
theorem determinant_of_adelicTrace (hA : AdelicTraceStatement.{u}) :
    DeterminantStatement.{u} := by
  intro F _ _ d _
  refine ⟨ideleLabel_eq_one_iff d, ideleLabel_diagonalUnits d, ideleLabel_inv d, ?_⟩
  intro z hz
  obtain ⟨L⟩ := labels_nonempty hA z hz
  exact ⟨⟨L⟩, labels_subsingleton z, localize_injective L, fun L' => labels_props L'⟩

/-- The rational and adelic determinant classification of Labesse–Langlands (5.7)–(5.8). -/
theorem determinant : DeterminantStatement.{u} :=
  determinant_of_adelicTrace adelicTrace

end Langlands.Stabilization.Elliptic.SL2
