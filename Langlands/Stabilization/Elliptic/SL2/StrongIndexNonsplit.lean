import Langlands.Stabilization.Elliptic.SL2.StrongIndexConjugation
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.GroupScheme.SpecialLinearRootGroups
import Langlands.GroupScheme.PointCentralizer

/-! # Strong representatives of `SL₂` have nonsplit trace -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Matrices

variable {R : Type*} [CommRing R]

/-- The determinant of `x • 1 + y • M` for a `2 × 2` matrix. -/
theorem det_smul_one_add_smul (M : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    (x • (1 : Matrix (Fin 2) (Fin 2) R) + y • M).det =
      x ^ 2 + x * y * M.trace + y ^ 2 * M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
    zero_add]
  ring

/-- Cayley–Hamilton for a `2 × 2` matrix. -/
theorem mul_self_fin_two (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;>
      ring

theorem trace_map_fin_two {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : (M.map φ).trace = φ M.trace := by
  simp [Matrix.trace_fin_two]

theorem det_map_fin_two {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : (M.map φ).det = φ M.det := by
  simp [Matrix.det_fin_two]

/-- The one-parameter subgroup `x ↦ 1 + x • Q` of a `2 × 2` matrix with zero trace and
determinant. -/
def unipotentMatrix (Q : Matrix (Fin 2) (Fin 2) R) (htr : Q.trace = 0) (hdet : Q.det = 0)
    (x : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨1 + x • Q, by
    have h := det_smul_one_add_smul Q 1 x
    rw [one_smul] at h
    rw [h, htr, hdet]
    ring⟩

theorem coe_unipotentMatrix (Q : Matrix (Fin 2) (Fin 2) R) (htr : Q.trace = 0)
    (hdet : Q.det = 0) (x : R) :
    (unipotentMatrix Q htr hdet x : Matrix (Fin 2) (Fin 2) R) = 1 + x • Q := rfl

theorem unipotentMatrix_zero (Q : Matrix (Fin 2) (Fin 2) R) (htr : Q.trace = 0)
    (hdet : Q.det = 0) : unipotentMatrix Q htr hdet 0 = 1 := by
  apply Subtype.ext
  rw [coe_unipotentMatrix, zero_smul, add_zero]
  rfl

theorem unipotentMatrix_add (Q : Matrix (Fin 2) (Fin 2) R) (htr : Q.trace = 0)
    (hdet : Q.det = 0) (x y : R) :
    unipotentMatrix Q htr hdet (x + y) =
      unipotentMatrix Q htr hdet x * unipotentMatrix Q htr hdet y := by
  have hQ : Q * Q = 0 := by rw [mul_self_fin_two, htr, hdet, zero_smul, zero_smul, sub_zero]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_unipotentMatrix, coe_unipotentMatrix,
    coe_unipotentMatrix]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hQ,
    smul_zero, add_zero, add_smul]
  abel

theorem mul_self_of_trace_det {P : Matrix (Fin 2) (Fin 2) R} (htr : P.trace = 1)
    (hdet : P.det = 0) : P * P = P := by
  rw [mul_self_fin_two, htr, hdet, one_smul, zero_smul, sub_zero]

/-- The one-parameter torus `g ↦ g⁻¹ • 1 + (g - g⁻¹) • P` of a `2 × 2` matrix with trace one
and determinant zero, that is, of a rank-one idempotent. -/
def torusMatrix (P : Matrix (Fin 2) (Fin 2) R) (htr : P.trace = 1) (hdet : P.det = 0)
    (g : Rˣ) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨(↑g⁻¹ : R) • 1 + ((g : R) - ↑g⁻¹) • P, by
    rw [det_smul_one_add_smul, htr, hdet]
    linear_combination Units.inv_mul g⟩

theorem coe_torusMatrix (P : Matrix (Fin 2) (Fin 2) R) (htr : P.trace = 1) (hdet : P.det = 0)
    (g : Rˣ) :
    (torusMatrix P htr hdet g : Matrix (Fin 2) (Fin 2) R) = (↑g⁻¹ : R) • 1 + ((g : R) - ↑g⁻¹) • P :=
  rfl

theorem torusMatrix_one (P : Matrix (Fin 2) (Fin 2) R) (htr : P.trace = 1) (hdet : P.det = 0) :
    torusMatrix P htr hdet 1 = 1 := by
  apply Subtype.ext
  rw [coe_torusMatrix]
  simp

theorem torusMatrix_mul (P : Matrix (Fin 2) (Fin 2) R) (htr : P.trace = 1) (hdet : P.det = 0)
    (g h : Rˣ) :
    torusMatrix P htr hdet (g * h) = torusMatrix P htr hdet g * torusMatrix P htr hdet h := by
  have hP := mul_self_of_trace_det htr hdet
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_torusMatrix, coe_torusMatrix, coe_torusMatrix]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hP, smul_smul,
    mul_inv_rev, Units.val_mul]
  module

/-- The parameter of the torus is recovered as the trace of the product with `P`. -/
theorem trace_torusMatrix_mul (P : Matrix (Fin 2) (Fin 2) R) (htr : P.trace = 1)
    (hdet : P.det = 0) (g : Rˣ) :
    ((torusMatrix P htr hdet g : Matrix (Fin 2) (Fin 2) R) * P).trace = g := by
  rw [coe_torusMatrix, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
    mul_self_of_trace_det htr hdet, ← add_smul, add_sub_cancel, Matrix.trace_smul, htr,
    smul_eq_mul, mul_one]

theorem torusMatrix_injective (P : Matrix (Fin 2) (Fin 2) R) (htr : P.trace = 1)
    (hdet : P.det = 0) : Function.Injective (torusMatrix P htr hdet) := by
  intro g h hgh
  apply Units.ext
  rw [← trace_torusMatrix_mul P htr hdet g, ← trace_torusMatrix_mul P htr hdet h, hgh]

/-- A `2 × 2` matrix is `x • 1 + y • D` as soon as its four entries are. -/
theorem eq_smul_one_add_smul_of_entries {M D : Matrix (Fin 2) (Fin 2) R} {x y : R}
    (h00 : M 0 0 = x + y * D 0 0) (h01 : M 0 1 = y * D 0 1) (h10 : M 1 0 = y * D 1 0)
    (h11 : M 1 1 = x + y * D 1 1) : M = x • 1 + y • D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- The commutant of a `2 × 2` matrix with an invertible off-diagonal entry or an invertible
difference of diagonal entries consists of the linear combinations of `1` and the matrix. -/
theorem exists_eq_smul_one_add_smul (D M : Matrix (Fin 2) (Fin 2) R) (h : M * D = D * M)
    (hD : (∃ w, w * D 0 1 = 1) ∨ (∃ w, w * D 1 0 = 1) ∨ (∃ w, w * (D 0 0 - D 1 1) = 1)) :
    ∃ x y : R, M = x • 1 + y • D := by
  have e00 : M 0 1 * D 1 0 = D 0 1 * M 1 0 := by
    have := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have e01 : M 0 0 * D 0 1 + M 0 1 * D 1 1 = D 0 0 * M 0 1 + D 0 1 * M 1 1 := by
    have := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have e10 : M 1 0 * D 0 0 + M 1 1 * D 1 0 = D 1 0 * M 0 0 + D 1 1 * M 1 0 := by
    have := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  rcases hD with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
  · refine ⟨M 0 0 - M 0 1 * w * D 0 0, M 0 1 * w, eq_smul_one_add_smul_of_entries ?_ ?_ ?_ ?_⟩
    · ring
    · linear_combination (-M 0 1) * hw
    · linear_combination (-M 1 0) * hw - w * e00
    · linear_combination (M 0 0 - M 1 1) * hw - w * e01
  · refine ⟨M 0 0 - M 1 0 * w * D 0 0, M 1 0 * w, eq_smul_one_add_smul_of_entries ?_ ?_ ?_ ?_⟩
    · ring
    · linear_combination (-M 0 1) * hw + w * e00
    · linear_combination (-M 1 0) * hw
    · linear_combination (M 0 0 - M 1 1) * hw + w * e10
  · refine ⟨M 0 0 - (M 0 0 - M 1 1) * w * D 0 0, (M 0 0 - M 1 1) * w,
      eq_smul_one_add_smul_of_entries ?_ ?_ ?_ ?_⟩
    · ring
    · linear_combination (-M 0 1) * hw - w * e01
    · linear_combination (-M 1 0) * hw + w * e10
    · linear_combination (M 0 0 - M 1 1) * hw

end Matrices

variable {F : Type} [Field F]

/-- The structure map of a test scheme over `Spec F`, as an algebra map on global sections. -/
abbrev testMap (T : Over (Spec (CommRingCat.of F))) : F →+* Γ(T.left, ⊤) :=
  algebraMap F (Endoscopy.EllipticSL2.testRing T)

theorem testMap_naturality {T T' : Over (Spec (CommRingCat.of F))} (a : T' ⟶ T) :
    a.left.appTop.hom.comp (testMap T) = testMap T' :=
  ((algΓ (CommRingCat.of F)).map a).unop.hom.comp_algebraMap

/-- On every test scheme, the pullback of a rational section of `SL₂` is its rational matrix
mapped along the structure map. -/
theorem pointsEquiv_toUnit_comp (x : SectionPoints F (group F))
    (T : Over (Spec (CommRingCat.of F))) :
    SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T (toUnit T ≫ x) =
      Matrix.SpecialLinearGroup.map (testMap T)
        (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x) := by
  rw [SpecialLinear.pointsEquiv_naturality]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  let t := SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F)
    (Over.mk (𝟙 (Spec (CommRingCat.of F)))) x i j
  change T.hom.appTop t =
    T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of F)).inv
      ((Scheme.ΓSpecIso (CommRingCat.of F)).hom t))
  rw [Iso.hom_inv_id_apply]

/-- Over the spectrum of an algebra, the transported coordinates of a rational section of
`SL₂` are the scalar extension of its rational matrix. -/
theorem map_pointsEquiv_toUnit_comp (x : SectionPoints F (group F))
    (R : CommAlgCat (CommRingCat.of F)) :
    Matrix.SpecialLinearGroup.map (Corepresented.affineSectionsAlgEquiv R).toRingEquiv.toRingHom
        (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) _
          (toUnit ((algSpec (CommRingCat.of F)).obj (op R)) ≫ x)) =
      Matrix.SpecialLinearGroup.map (algebraMap F R)
        (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x) := by
  rw [pointsEquiv_toUnit_comp]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact (Corepresented.affineSectionsAlgEquiv R).commutes _

/-- The matrix coordinates of a rational section are its rational matrix. -/
theorem coordinates_extendSection_eq (x : SectionPoints F (group F)) :
    coordinates F F (extendSection F (group F) F x) =
      SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x := by
  refine ((affinePointsEquiv_eq_map_pointsEquiv (CommAlgCat.of F F) _).trans
    (map_pointsEquiv_toUnit_comp x (CommAlgCat.of F F))).trans ?_
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rfl

/-- Membership in the centralizer of a rational section of `SL₂`, in matrix coordinates. -/
theorem mem_pointCentralizer_iff (x : SectionPoints F (group F))
    {T : Over (Spec (CommRingCat.of F))} (c : T ⟶ (group F).X) :
    c ∈ ((group F).pointCentralizer x).carrier T ↔
      SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T c *
          Matrix.SpecialLinearGroup.map (testMap T)
            (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x) =
        Matrix.SpecialLinearGroup.map (testMap T)
            (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x) *
          SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T c := by
  rw [mem_pointCentralizer, ← (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective.eq_iff,
    map_mul, map_mul, pointsEquiv_toUnit_comp]

section Lift

universe u

variable {S : Scheme.{u}} {G H K : GroupScheme S} {Φ : SubgroupFunctor G} {i : K ⟶ G}

/-- A natural family of point maps with values in a represented subgroup functor, as maps to
the points of the representing group scheme. -/
def liftPointsHom (hi : Φ.IsRepresentedBy i) (ψ : ∀ T : Over S, (T ⟶ H.X) →* (T ⟶ G.X))
    (hmem : ∀ (T : Over S) (x : T ⟶ H.X), ψ T x ∈ Φ.carrier T) (T : Over S) :
    (T ⟶ H.X) →* (T ⟶ K.X) :=
  (hi.pointsEquiv T).symm.toMonoidHom.comp ((ψ T).codRestrict (Φ.carrier T) (hmem T))

theorem liftPointsHom_naturality (hi : Φ.IsRepresentedBy i)
    (ψ : ∀ T : Over S, (T ⟶ H.X) →* (T ⟶ G.X))
    (hψ : ∀ {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ H.X), ψ T' (a ≫ x) = a ≫ ψ T x)
    (hmem : ∀ (T : Over S) (x : T ⟶ H.X), ψ T x ∈ Φ.carrier T) {T T' : Over S} (a : T' ⟶ T)
    (x : T ⟶ H.X) :
    liftPointsHom hi ψ hmem T' (a ≫ x) = a ≫ liftPointsHom hi ψ hmem T x := by
  apply (hi.pointsEquiv T').injective
  apply Subtype.ext
  simp only [liftPointsHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply, MonoidHom.codRestrict_apply,
    SubgroupFunctor.IsRepresentedBy.pointsEquiv_comp]
  exact hψ a x

/-- A natural family of point maps with values in a represented subgroup functor, as a
homomorphism into the representing group scheme. -/
def liftPoints (hi : Φ.IsRepresentedBy i) (ψ : ∀ T : Over S, (T ⟶ H.X) →* (T ⟶ G.X))
    (hψ : ∀ {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ H.X), ψ T' (a ≫ x) = a ≫ ψ T x)
    (hmem : ∀ (T : Over S) (x : T ⟶ H.X), ψ T x ∈ Φ.carrier T) : H ⟶ K :=
  homOfPoints (liftPointsHom hi ψ hmem) (liftPointsHom_naturality hi ψ hψ hmem)

theorem liftPoints_comp (hi : Φ.IsRepresentedBy i) (ψ : ∀ T : Over S, (T ⟶ H.X) →* (T ⟶ G.X))
    (hψ : ∀ {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ H.X), ψ T' (a ≫ x) = a ≫ ψ T x)
    (hmem : ∀ (T : Over S) (x : T ⟶ H.X), ψ T x ∈ Φ.carrier T) (T : Over S) (x : T ⟶ H.X) :
    (x ≫ (liftPoints hi ψ hψ hmem).hom.hom) ≫ i.hom.hom = ψ T x :=
  (congrArg (· ≫ i.hom.hom)
    (comp_homOfPoints _ (liftPointsHom_naturality hi ψ hψ hmem) T x)).trans
    (hi.pointsEquiv_symm_comp _)

end Lift

/-- A choice for `SL₂` whose maximal torus is isomorphic to `𝔾_m` is not elliptic: the
isomorphism, transported to the preimage torus, gives a rational character and cocharacter
pairing to `1`. -/
theorem not_isEllipticTorus_of_iso (a : Choice F (group F))
    (E : a.torus ≅ Gm (Spec (CommRingCat.of F))) : ¬ IsEllipticTorus a := by
  have := (choice_parts a).2
  apply not_isEllipticTorus_of_pairing a (a.scToTorus ≫ E.hom) (E.inv ≫ inv a.scToTorus)
  rw [latticePairing_apply, Category.assoc, ← Category.assoc (inv a.scToTorus),
    IsIso.inv_hom_id, Category.id_comp, Iso.inv_hom_id, gmEndEquiv_id]
  exact one_ne_zero

/-- The one-parameter unipotent subgroup `x ↦ 1 + x N` on points, for a rational matrix with
zero trace and determinant. -/
def unipotentPoints (N : Matrix (Fin 2) (Fin 2) F) (htr : N.trace = 0) (hdet : N.det = 0)
    (T : Over (Spec (CommRingCat.of F))) :
    (T ⟶ (VectorGroup.groupScheme (CommRingCat.of F) 1).X) →* (T ⟶ (group F).X) where
  toFun x := (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).symm
    (unipotentMatrix (N.map (testMap T)) (by rw [trace_map_fin_two, htr, map_zero])
      (by rw [det_map_fin_two, hdet, map_zero])
      ((VectorGroup.coordinates (CommRingCat.of F) 1 T x).toAdd 0))
  map_one' := by
    apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
    simp only [MulEquiv.apply_symm_apply, map_one]
    exact unipotentMatrix_zero _ _ _
  map_mul' x y := by
    apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
    simp only [MulEquiv.apply_symm_apply, map_mul]
    exact unipotentMatrix_add _ _ _ _ _

theorem pointsEquiv_unipotentPoints (N : Matrix (Fin 2) (Fin 2) F) (htr : N.trace = 0)
    (hdet : N.det = 0) (T : Over (Spec (CommRingCat.of F)))
    (x : T ⟶ (VectorGroup.groupScheme (CommRingCat.of F) 1).X) :
    (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T (unipotentPoints N htr hdet T x) :
        Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) =
      1 + (VectorGroup.coordinates (CommRingCat.of F) 1 T x).toAdd 0 • N.map (testMap T) := by
  simp only [unipotentPoints, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
  rfl

theorem unipotentPoints_naturality (N : Matrix (Fin 2) (Fin 2) F) (htr : N.trace = 0)
    (hdet : N.det = 0) {T T' : Over (Spec (CommRingCat.of F))} (a : T' ⟶ T)
    (x : T ⟶ (VectorGroup.groupScheme (CommRingCat.of F) 1).X) :
    unipotentPoints N htr hdet T' (a ≫ x) = a ≫ unipotentPoints N htr hdet T x := by
  apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T').injective
  rw [SpecialLinear.pointsEquiv_naturality]
  apply Subtype.ext
  rw [pointsEquiv_unipotentPoints, Matrix.SpecialLinearGroup.map_apply_coe,
    pointsEquiv_unipotentPoints, VectorGroup.coordinates_comp, ← testMap_naturality a]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The structure map of the base test scheme is the inverse of the global sections
isomorphism of `Spec F`. -/
theorem testMap_unit_apply (c : F) :
    testMap (Over.mk (𝟙 (Spec (CommRingCat.of F)))) c =
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv c := by
  change Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of F)))
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv c) = _
  rfl

theorem eq_zero_of_testMap_unit_eq_zero {c : F}
    (h : testMap (Over.mk (𝟙 (Spec (CommRingCat.of F)))) c = 0) : c = 0 := by
  rw [testMap_unit_apply] at h
  have h' := congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom h
  rwa [Iso.inv_hom_id_apply, map_zero] at h'

/-- The unipotent points lie in the centralizer of a rational section commuting with `N`. -/
theorem unipotentPoints_mem (x : SectionPoints F (group F))
    (N : Matrix (Fin 2) (Fin 2) F) (htr : N.trace = 0) (hdet : N.det = 0)
    (hN : N * (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F) =
      (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F) * N)
    (T : Over (Spec (CommRingCat.of F)))
    (y : T ⟶ (VectorGroup.groupScheme (CommRingCat.of F) 1).X) :
    unipotentPoints N htr hdet T y ∈ ((group F).pointCentralizer x).carrier T := by
  rw [mem_pointCentralizer_iff]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    pointsEquiv_unipotentPoints, Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply]
  have hN' : N.map (testMap T) *
      (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F).map
        (testMap T) =
      (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F).map
        (testMap T) * N.map (testMap T) := by
    rw [← Matrix.map_mul, hN, Matrix.map_mul]
  rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hN']

/-- If the unipotent points of `N` are trivial on every test scheme, then `N = 0`. -/
theorem eq_zero_of_unipotentPoints_eq_one (N : Matrix (Fin 2) (Fin 2) F) (htr : N.trace = 0)
    (hdet : N.det = 0) (h : ∀ (T : Over (Spec (CommRingCat.of F)))
      (y : T ⟶ (VectorGroup.groupScheme (CommRingCat.of F) 1).X),
      unipotentPoints N htr hdet T y = 1) : N = 0 := by
  ext i j
  have h2 := congrArg (fun z => (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) _ z).1 i j)
    (h (Over.mk (𝟙 (Spec (CommRingCat.of F))))
      ((VectorGroup.coordinates (CommRingCat.of F) 1 _).symm (Multiplicative.ofAdd fun _ => 1)))
  simp only [pointsEquiv_unipotentPoints, MulEquiv.apply_symm_apply, toAdd_ofAdd, one_smul,
    map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.add_apply, Matrix.map_apply,
    add_eq_left] at h2
  exact eq_zero_of_testMap_unit_eq_zero h2

/-- A rational matrix with zero trace and determinant commuting with a rational section whose
centralizer is represented by a torus vanishes. -/
theorem eq_zero_of_commute_of_isTorus (x : SectionPoints F (group F))
    {K : GroupScheme (Spec (CommRingCat.of F))} {i : K ⟶ group F}
    (hc : ((group F).pointCentralizer x).IsRepresentedBy i) (hK : IsTorus K)
    (N : Matrix (Fin 2) (Fin 2) F) (htr : N.trace = 0) (hdet : N.det = 0)
    (hN : N * (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F) =
      (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F) * N) :
    N = 0 := by
  have := VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) 1
  apply eq_zero_of_unipotentPoints_eq_one N htr hdet
  intro T y
  have h1 := liftPoints_comp hc (unipotentPoints N htr hdet)
    (fun a y => unipotentPoints_naturality N htr hdet a y) (unipotentPoints_mem x N htr hdet hN) T y
  rw [(VectorGroup.isUnipotent F 1).comp_eq_one_of_isTorus hK _ T y, MonObj.one_comp] at h1
  exact h1.symm

/-- A rational rank-one idempotent stays non-scalar after any scalar extension: one of its
off-diagonal entries or the difference of its diagonal entries becomes invertible. -/
theorem exists_inv_entry_map {R : Type*} [CommRing R] (φ : F →+* R)
    (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1) (hdet : P.det = 0) :
    (∃ w, w * P.map φ 0 1 = 1) ∨ (∃ w, w * P.map φ 1 0 = 1) ∨
      (∃ w, w * (P.map φ 0 0 - P.map φ 1 1) = 1) := by
  simp only [Matrix.map_apply]
  by_cases h01 : P 0 1 = 0
  · by_cases h10 : P 1 0 = 0
    · right; right
      have hne : P 0 0 - P 1 1 ≠ 0 := by
        intro h
        rw [Matrix.trace_fin_two] at htr
        rw [Matrix.det_fin_two, h01, h10] at hdet
        have h1 : P 1 1 = P 0 0 := (sub_eq_zero.mp h).symm
        rw [h1] at htr hdet
        have h0 : P 0 0 = 0 := by
          have : P 0 0 * P 0 0 = 0 := by linear_combination hdet
          exact mul_self_eq_zero.mp this
        rw [h0] at htr
        exact zero_ne_one (by linear_combination htr)
      exact ⟨φ (P 0 0 - P 1 1)⁻¹, by rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
    · right; left
      exact ⟨φ (P 1 0)⁻¹, by rw [← map_mul, inv_mul_cancel₀ h10, map_one]⟩
  · left
    exact ⟨φ (P 0 1)⁻¹, by rw [← map_mul, inv_mul_cancel₀ h01, map_one]⟩

/-- The one-parameter torus of a rational rank-one idempotent, on points. -/
def torusPoints (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1) (hdet : P.det = 0)
    (T : Over (Spec (CommRingCat.of F))) :
    (T ⟶ (Gm (Spec (CommRingCat.of F))).X) →* (T ⟶ (group F).X) where
  toFun g := (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).symm
    (torusMatrix (P.map (testMap T)) (by rw [trace_map_fin_two, htr, map_one])
      (by rw [det_map_fin_two, hdet, map_zero]) (Gm.pointsEquiv _ T g))
  map_one' := by
    apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
    simp only [MulEquiv.apply_symm_apply, map_one]
    exact torusMatrix_one _ _ _
  map_mul' g h := by
    apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
    simp only [MulEquiv.apply_symm_apply, map_mul]
    exact torusMatrix_mul _ _ _ _ _

theorem pointsEquiv_torusPoints (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1)
    (hdet : P.det = 0) (T : Over (Spec (CommRingCat.of F)))
    (g : T ⟶ (Gm (Spec (CommRingCat.of F))).X) :
    SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T (torusPoints P htr hdet T g) =
      torusMatrix (P.map (testMap T)) (by rw [trace_map_fin_two, htr, map_one])
        (by rw [det_map_fin_two, hdet, map_zero]) (Gm.pointsEquiv _ T g) := by
  simp only [torusPoints, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]

theorem torusPoints_naturality (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1)
    (hdet : P.det = 0) {T T' : Over (Spec (CommRingCat.of F))} (a : T' ⟶ T)
    (g : T ⟶ (Gm (Spec (CommRingCat.of F))).X) :
    torusPoints P htr hdet T' (a ≫ g) = a ≫ torusPoints P htr hdet T g := by
  apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T').injective
  rw [SpecialLinear.pointsEquiv_naturality]
  apply Subtype.ext
  rw [pointsEquiv_torusPoints, Matrix.SpecialLinearGroup.map_apply_coe, pointsEquiv_torusPoints,
    coe_torusMatrix, coe_torusMatrix, Gm.pointsEquiv_naturality, ← testMap_naturality a]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The one-parameter torus of a rational rank-one idempotent, as a homomorphism from `𝔾_m`. -/
def torusHom (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1) (hdet : P.det = 0) :
    (Gm (Spec (CommRingCat.of F))).toGrp ⟶ group F :=
  homOfPoints (torusPoints P htr hdet) (fun a g => torusPoints_naturality P htr hdet a g)

theorem comp_torusHom (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1) (hdet : P.det = 0)
    (T : Over (Spec (CommRingCat.of F))) (g : T ⟶ (Gm (Spec (CommRingCat.of F))).X) :
    g ≫ (torusHom P htr hdet).hom.hom = torusPoints P htr hdet T g :=
  comp_homOfPoints _ _ T g

theorem mono_torusHom (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1) (hdet : P.det = 0) :
    Mono (torusHom P htr hdet).hom.hom := by
  constructor
  intro X y z h
  apply (Gm.pointsEquiv _ X).injective
  have h' := congrArg (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) X) h
  rw [comp_torusHom, comp_torusHom, pointsEquiv_torusPoints, pointsEquiv_torusPoints] at h'
  exact torusMatrix_injective _ _ _ h'

/-- If a rational section is a combination of `1` and a rational rank-one idempotent `P` with
nonzero coefficient of `P`, its centralizer is represented by the one-parameter torus of `P`,
so every torus representing the centralizer is isomorphic to `𝔾_m`. -/
theorem nonempty_iso_gm (x : SectionPoints F (group F))
    {K : GroupScheme (Spec (CommRingCat.of F))} {i : K ⟶ group F}
    (hc : ((group F).pointCentralizer x).IsRepresentedBy i)
    (P : Matrix (Fin 2) (Fin 2) F) (htr : P.trace = 1) (hdet : P.det = 0) (c m : F)
    (hP : P = c • ((SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F x :
      Matrix (Fin 2) (Fin 2) F) - m • 1)) :
    Nonempty (K ≅ (Gm (Spec (CommRingCat.of F))).toGrp) := by
  have hmono := mono_torusHom P htr hdet
  have hle : (group F).pointCentralizer x ≤ SubgroupFunctor.range (torusHom P htr hdet) := by
    intro T z hz
    rw [mem_pointCentralizer_iff] at hz
    have hz' := congrArg Subtype.val hz
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply] at hz'
    have hdetz := (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T z).2
    generalize hM : (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T z :
      Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) = M at hz' hdetz
    have hPmap : P.map (testMap T) = testMap T c • ((SpecialLinear.Root.rationalMatrixEquiv
        (n := Fin 2) F x : Matrix (Fin 2) (Fin 2) F).map (testMap T) - testMap T m • 1) := by
      rw [hP]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hcomm : M * P.map (testMap T) = P.map (testMap T) * M := by
      rw [hPmap]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, one_mul, hz']
    obtain ⟨a, b, hab⟩ := exists_eq_smul_one_add_smul _ M hcomm
      (exists_inv_entry_map (testMap T) P htr hdet)
    have hdetM : a * (a + b) = 1 := by
      have h1 : M.det = 1 := hdetz
      rw [hab, det_smul_one_add_smul, trace_map_fin_two, det_map_fin_two, htr, hdet, map_one,
        map_zero] at h1
      linear_combination h1
    let g : (Γ(T.left, ⊤))ˣ := ⟨a + b, a, by linear_combination hdetM, by linear_combination hdetM⟩
    refine SubgroupFunctor.mem_range.mpr ⟨(Gm.pointsEquiv _ T).symm g, ?_⟩
    rw [comp_torusHom]
    apply (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
    apply Subtype.ext
    rw [pointsEquiv_torusPoints, coe_torusMatrix, MulEquiv.apply_symm_apply, hM, hab]
    change a • (1 : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) + ((a + b) - a) • P.map (testMap T) = _
    rw [add_sub_cancel_left]
  have hrep : ((group F).pointCentralizer x).IsRepresentedBy (torusHom P htr hdet) :=
    ⟨hmono, range_eq_pointCentralizer (x := x) (h := hle)⟩
  exact ⟨hc.isoOfIsRepresentedBy hrep⟩

/-- **Strong representatives of `SL₂` have nonsplit trace.** For every strongly regular elliptic
representative with a rational point, `t² - 4` is not a square in `F`, where `t` is the trace
of its rational matrix. -/
theorem strongRepresentative_nonsplit {F : Type} [Field F] [NumberField F]
    (r : StrongRepresentative F (group F)) :
    ¬ IsSquare ((coordinates F F (extendSection F (group F) F r.element)).val.trace ^ 2 - 4) := by
  rw [coordinates_extendSection_eq]
  rintro ⟨s, hs⟩
  have hc : ((group F).pointCentralizer r.element).IsRepresentedBy r.a.inclusion :=
    r.centralizer
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  set ρ : Matrix (Fin 2) (Fin 2) F :=
    (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F r.element : Matrix (Fin 2) (Fin 2) F)
    with hρ
  have hdetρ : ρ.det = 1 := (SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F r.element).2
  change ρ.trace ^ 2 - 4 = s * s at hs
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero] at hs
    set ε := ρ.trace / 2 with hε
    have htε : ρ.trace = 2 * ε := by rw [hε]; field_simp
    by_cases hscalar : ρ = ε • 1
    · have hN := eq_zero_of_commute_of_isTorus r.element hc r.a.isMaximal.1 !![0, 1; 0, 0]
        (by simp [Matrix.trace_fin_two]) (by simp [Matrix.det_fin_two])
        (by rw [← hρ, hscalar, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
      have := congrFun (congrFun hN 0) 1
      simp at this
    · apply hscalar
      have hN := eq_zero_of_commute_of_isTorus r.element hc r.a.isMaximal.1 (ρ - ε • 1)
        (by
          rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, htε]
          simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
          ring)
        (by
          have h := det_smul_one_add_smul ρ (-ε) 1
          rw [one_smul, neg_smul, neg_add_eq_sub, htε, hdetρ] at h
          rw [h]
          rw [htε] at hs
          linear_combination (-1 / 4 : F) * hs)
        (by rw [← hρ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])
      exact sub_eq_zero.mp hN
  · set m₀ := (ρ.trace - s) / 2 with hm₀
    have hm₀2 : 2 * m₀ = ρ.trace - s := by rw [hm₀]; field_simp
    have htr : (s⁻¹ • (ρ - m₀ • 1)).trace = 1 := by
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
      simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
      rw [mul_comm m₀ 2, hm₀2, sub_sub_cancel, inv_mul_cancel₀ hs0]
    have hdet : (s⁻¹ • (ρ - m₀ • 1)).det = 0 := by
      have h := det_smul_one_add_smul ρ (-(s⁻¹ * m₀)) s⁻¹
      have he : s⁻¹ • (ρ - m₀ • 1) = (-(s⁻¹ * m₀)) • (1 : Matrix (Fin 2) (Fin 2) F) + s⁻¹ • ρ := by
        rw [smul_sub, smul_smul, neg_smul]; abel
      rw [he, h, hdetρ]
      have hq : m₀ ^ 2 - m₀ * ρ.trace + 1 = 0 := by
        linear_combination ((2 * m₀ - ρ.trace - s) / 4) * hm₀2 + (-1 / 4 : F) * hs
      have hfac : (-(s⁻¹ * m₀)) ^ 2 + (-(s⁻¹ * m₀)) * s⁻¹ * ρ.trace + s⁻¹ ^ 2 * 1 =
          s⁻¹ ^ 2 * (m₀ ^ 2 - m₀ * ρ.trace + 1) := by ring
      rw [hfac, hq, mul_zero]
    obtain ⟨E⟩ := nonempty_iso_gm r.element hc (s⁻¹ • (ρ - m₀ • 1)) htr hdet s⁻¹ m₀ rfl
    exact not_isEllipticTorus_of_iso r.a (CommGroupScheme.isoOfGroupIso E) r.elliptic

end Langlands.Stabilization.Elliptic.SL2
