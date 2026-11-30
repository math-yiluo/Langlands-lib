import Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModel
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent

/-! # The Lie lattice of an adapted integral model of a multipliable root group

For adapted chart data `D` (module `RootHeisenbergAdaptedModel`), the Lie lattice of the integral
model `D.model` consists of the tangent vectors of `U_K` whose chart coordinates over the dual
numbers are `(ε B_V a, ε B_W b)` with `a`, `b` integral: the quadratic correction does not
contribute to first order.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

section DualNumbers

variable (A : Type u) [CommRing A]

/-- The dual-number test scheme `Spec A[ε]` over `Spec A`. -/
abbrev dualTest : Over (Spec (CommRingCat.of A)) :=
  (algSpec (CommRingCat.of A)).obj (op (CommAlgCat.of (CommRingCat.of A) (DualNumber A)))

/-- The global sections of `Spec A[ε]` are `A[ε]`. -/
def dualSections : DualNumber A →+* Γ((dualTest A).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv.hom

/-- The element `ε z` of the global sections of `Spec A[ε]`. -/
def epsSection (z : A) : Γ((dualTest A).left, ⊤) := dualSections A (TrivSqZeroExt.inr z)

theorem testRingHom_dualTest (z : A) :
    testRingHom (dualTest A) z =
      dualSections A (algebraMap (CommRingCat.of A) (DualNumber A) z) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap (CommRingCat.of A) (DualNumber A)))) z).symm

theorem testRingHom_dualTest_mul_epsSection (z w : A) :
    testRingHom (dualTest A) z * epsSection A w = epsSection A (z * w) := by
  rw [testRingHom_dualTest, epsSection, epsSection, ← map_mul]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← TrivSqZeroExt.inr_smul,
    smul_eq_mul]

theorem epsSection_mul_epsSection (z w : A) : epsSection A z * epsSection A w = 0 := by
  rw [epsSection, epsSection, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]

theorem epsSection_add (z w : A) : epsSection A z + epsSection A w = epsSection A (z + w) := by
  rw [epsSection, epsSection, epsSection, ← map_add, TrivSqZeroExt.inr_add]

theorem epsSection_zero : epsSection A 0 = 0 := by
  rw [epsSection, TrivSqZeroExt.inr_zero, map_zero]

theorem epsSection_sum {σ : Type*} (s : Finset σ) (f : σ → A) :
    ∑ i ∈ s, epsSection A (f i) = epsSection A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [epsSection_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, epsSection_add]

end DualNumbers

section EpsCoordinates

variable {A : Type u} [CommRing A]

theorem matrixVec_testRingHom_epsSection {n n' : ℕ} (M : Fin n → Fin n' → A) (z : Fin n → A) :
    VectorBilinearCoordinate.matrixVec (fun i k => testRingHom (dualTest A) (M i k))
        (fun i => epsSection A (z i)) =
      fun k => epsSection A (VectorBilinearCoordinate.matrixVec M z k) := by
  funext k
  simp only [VectorBilinearCoordinate.matrixVec]
  rw [← epsSection_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, testRingHom_dualTest_mul_epsSection, mul_comm]

theorem quad_testRingHom_epsSection {n n' : ℕ} (q : Fin n → Fin n → Fin n' → A)
    (z : Fin n → A) :
    VectorBilinearCoordinate.quad (fun i j l => testRingHom (dualTest A) (q i j l))
      (fun i => epsSection A (z i)) = 0 := by
  funext l
  simp only [VectorBilinearCoordinate.quad, VectorBilinearCoordinate.form, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [mul_assoc, epsSection_mul_epsSection, mul_zero]

end EpsCoordinates

section Lie

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra k K]
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

omit [IsDomain R] [IsFractionRing R K] in
/-- The quadratic coordinate change of first-order points. -/
theorem quadEquiv_epsSection (x : Fin d → K) (w : Fin m → K) :
    D.quadEquiv (dualTest K) ⟨fun i => epsSection K (x i), fun l => epsSection K (w l)⟩ =
      ⟨fun i => epsSection K (VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BV : Matrix (Fin d) (Fin d) K) i j) x i),
        fun l => epsSection K (VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j) w l)⟩ := by
  rw [quadEquiv_apply]
  ext l
  · simp only [VectorBilinearCoordinate.Coordinates.vec_quadMap]
    exact congrFun (matrixVec_testRingHom_epsSection _ x) l
  · simp only [VectorBilinearCoordinate.Coordinates.center_quadMap, Pi.add_apply]
    have h1 := congrFun (matrixVec_testRingHom_epsSection
      (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j) w) l
    have h2 := congrFun (quad_testRingHom_epsSection D.q x) l
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)

end AdaptedChart

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

omit [IsDomain R] [IsFractionRing R K] in
/-- Coordinates of the affine base-change of a point of the generic fibre. -/
theorem vec_pointsEquiv_affineBaseChangeEquiv
    (x : dualTest K ⟶ ((GroupScheme.baseChange (Spec.algebraMap R K)).obj D.group).X) (l : Fin d) :
    (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
        (Lie.affineBaseChangeEquiv R K D.group (DualNumber K) x)).vec l =
      (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
        (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group (dualTest K) x)).vec l := by
  change (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
      ((Lie.affineBaseTestIso R K (DualNumber K)).inv ≫
        GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group (dualTest K) x)).vec l = _
  rw [VectorBilinearCoordinate.vec_pointsEquiv_comp]
  rfl

omit [IsDomain R] [IsFractionRing R K] in
theorem center_pointsEquiv_affineBaseChangeEquiv
    (x : dualTest K ⟶ ((GroupScheme.baseChange (Spec.algebraMap R K)).obj D.group).X) (l : Fin m) :
    (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
        (Lie.affineBaseChangeEquiv R K D.group (DualNumber K) x)).center l =
      (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
        (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group (dualTest K) x)).center l := by
  change (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
      ((Lie.affineBaseTestIso R K (DualNumber K)).inv ≫
        GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group (dualTest K) x)).center l = _
  rw [VectorBilinearCoordinate.center_pointsEquiv_comp]
  rfl

end AdaptedChart

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

/-- The first-order point of `D.group` over `R[ε]` with coordinates `(ε a, ε b)`. -/
def epsPoint (a : Fin d → R) (b : Fin m → R) : Lie.AffinePoints D.group (DualNumber R) :=
  (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (dualTest R)).symm
    ⟨fun i => epsSection R (a i), fun l => epsSection R (b l)⟩

/-- The test scheme `Spec K[ε]` over `Spec R`. -/
abbrev dualTestOver : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) (DualNumber K)))

omit [IsDomain R] [IsFractionRing R K] in
theorem vec_pointsEquiv_affineMap_epsPoint (a : Fin d → R) (b : Fin m → R) (l : Fin d) :
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
        ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (dualTestOver (R := R) (K := K))
          (Lie.affineMap D.group (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId R K))
            (D.epsPoint a b))).vec l) = TrivSqZeroExt.inr (algebraMap R K (a l)) := by
  rw [Lie.affineMap_apply, VectorBilinearCoordinate.vec_pointsEquiv_comp, epsPoint,
    MulEquiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (R := DualNumber R) (S := DualNumber K)
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R)
        (Algebra.ofId R K)).toRingHom))
    (TrivSqZeroExt.inr (a l))
  change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    (((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv ≫
      (Spec.map (CommRingCat.ofHom (R := DualNumber R) (S := DualNumber K)
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R)
          (Algebra.ofId R K)).toRingHom)).appTop)
      (TrivSqZeroExt.inr (a l))) = _
  rw [← h, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  exact GeneralLinear.DualNumber.coefficientMap_inr _ _

omit [IsDomain R] [IsFractionRing R K] in
theorem center_pointsEquiv_affineMap_epsPoint (a : Fin d → R) (b : Fin m → R) (l : Fin m) :
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
        ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (dualTestOver (R := R) (K := K))
          (Lie.affineMap D.group (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId R K))
            (D.epsPoint a b))).center l) = TrivSqZeroExt.inr (algebraMap R K (b l)) := by
  rw [Lie.affineMap_apply, VectorBilinearCoordinate.center_pointsEquiv_comp, epsPoint,
    MulEquiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (R := DualNumber R) (S := DualNumber K)
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R)
        (Algebra.ofId R K)).toRingHom))
    (TrivSqZeroExt.inr (b l))
  change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    (((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv ≫
      (Spec.map (CommRingCat.ofHom (R := DualNumber R) (S := DualNumber K)
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R)
          (Algebra.ofId R K)).toRingHom)).appTop)
      (TrivSqZeroExt.inr (b l))) = _
  rw [← h, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  exact GeneralLinear.DualNumber.coefficientMap_inr _ _

end AdaptedChart

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

omit [IsDomain R] [IsFractionRing R K] in
/-- Coordinates of points of `D.group` are natural in the coefficient algebra. -/
theorem vec_pointsEquiv_affineMap {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (w : Lie.AffinePoints D.group A) (l : Fin d) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom
        ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
          ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) B)))
          (Lie.affineMap D.group f w)).vec l) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
          ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) A))) w).vec l)) := by
  rw [Lie.affineMap_apply, VectorBilinearCoordinate.vec_pointsEquiv_comp]
  exact congrArg (fun q => q.hom ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
    ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) A))) w).vec l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

omit [IsDomain R] [IsFractionRing R K] in
theorem center_pointsEquiv_affineMap {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (w : Lie.AffinePoints D.group A) (l : Fin m) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom
        ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
          ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) B)))
          (Lie.affineMap D.group f w)).center l) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
          ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) A))) w).center l)) := by
  rw [Lie.affineMap_apply, VectorBilinearCoordinate.center_pointsEquiv_comp]
  exact congrArg (fun q => q.hom ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
    ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) A))) w).center l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

end AdaptedChart

section LieLattice

variable [IsAffineHom U.X.hom]

local instance baseChangedAffine : IsAffineHom (GaloisPointComparison.baseChanged k K U).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd U.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  infer_instance

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

omit [IsAffineHom U.X.hom] in
theorem genericIso_inv_hom (Y : dualTest K ⟶ (GaloisPointComparison.baseChanged k K U).X) :
    (Y ≫ (D.model he he' hb).genericIso.inv.hom.hom) ≫
      (D.model he he' hb).genericIso.hom.hom.hom = Y := by
  have hi : (D.model he he' hb).genericIso.inv.hom.hom ≫
      (D.model he he' hb).genericIso.hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) (D.model he he' hb).genericIso.inv_hom_id
  rw [Category.assoc, hi, Category.comp_id]

include he he' hb in
/-- **Tangent vectors with integral chart coordinates lie in the Lie lattice of the model.** -/
theorem mem_lieLattice_of_basePointsEquiv_eq
    (Y : GenericLie R (GaloisPointComparison.baseChanged k K U)) (a : Fin d → R) (b : Fin m → R)
    (hY : basePointsEquiv he he' hb (dualTest K) (Additive.toMul Y).val =
      ⟨fun i => epsSection K (VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BV : Matrix (Fin d) (Fin d) K) i j) (fun i => algebraMap R K (a i)) i),
        fun l => epsSection K (VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j) (fun l => algebraMap R K (b l)) l)⟩) :
    Y ∈ (D.model he he' hb).lieLattice := by
  have h1 := D.basePointsEquiv_genericIso he he' hb (dualTest K)
    ((Additive.toMul Y).val ≫ (D.model he he' hb).genericIso.inv.hom.hom)
  have h1' := (congrArg (basePointsEquiv he he' hb (dualTest K))
    (D.genericIso_inv_hom he he' hb (Additive.toMul Y).val)).symm.trans h1
  rw [hY, genericPointsEquiv_apply] at h1'
  have hq := D.quadEquiv_epsSection (fun i => algebraMap R K (a i)) (fun l => algebraMap R K (b l))
  have hP := (D.quadEquiv (dualTest K)).injective (hq.trans h1')
  refine IntegralModel.mem_lieLattice_of_affineBaseChangeEquiv_eq (D.model he he' hb) Y
    (D.epsPoint a b) ?_
  apply VectorBilinearCoordinate.points_ext
  · intro l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _ =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _
    refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      (D.vec_pointsEquiv_affineBaseChangeEquiv _ l)).trans ?_
    refine Eq.trans ?_ (D.vec_pointsEquiv_affineMap_epsPoint a b l).symm
    have hv := congrArg (fun p => VectorBilinearCoordinate.Coordinates.vec p l) hP
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom hv.symm).trans
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))) _)
  · intro l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _ =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _
    refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      (D.center_pointsEquiv_affineBaseChangeEquiv _ l)).trans ?_
    refine Eq.trans ?_ (D.center_pointsEquiv_affineMap_epsPoint a b l).symm
    have hv := congrArg (fun p => VectorBilinearCoordinate.Coordinates.center p l) hP
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom hv.symm).trans
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))) _)


include he he' hb in
/-- **Tangent vectors in the Lie lattice of the model have integral chart coordinates.** -/
theorem exists_basePointsEquiv_eq_of_mem_lieLattice
    (Y : GenericLie R (GaloisPointComparison.baseChanged k K U))
    (hY : Y ∈ (D.model he he' hb).lieLattice) :
    ∃ (a : Fin d → R) (b : Fin m → R), basePointsEquiv he he' hb (dualTest K) (Additive.toMul Y).val =
      ⟨fun i => epsSection K (VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BV : Matrix (Fin d) (Fin d) K) i j) (fun i => algebraMap R K (a i)) i),
        fun l => epsSection K (VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j) (fun l => algebraMap R K (b l)) l)⟩ := by
  obtain ⟨X, rfl⟩ := hY
  have hred : Lie.reduction D.group (Additive.toMul X).val = 1 := (Additive.toMul X).property
  let w := (Additive.toMul X).val
  let cw := VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (dualTest R) w
  have hone : VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of (CommRingCat.of R) R)))
      (Lie.affineMap D.group (TrivSqZeroExt.fstHom (CommRingCat.of R) R R) w) = 1 := by
    change VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
      (Lie.reduction D.group w) = 1
    rw [hred, map_one]
  have hfv : ∀ i, ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom (cw.vec i)).fst = 0 := by
    intro i
    have h := D.vec_pointsEquiv_affineMap (TrivSqZeroExt.fstHom (CommRingCat.of R) R R) w i
    rw [hone] at h
    have h' := h.symm
    rw [VectorBilinearCoordinate.Coordinates.vec_one, Pi.zero_apply] at h'
    exact h'.trans (map_zero _)
  have hfc : ∀ l, ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom (cw.center l)).fst = 0 := by
    intro l
    have h := D.center_pointsEquiv_affineMap (TrivSqZeroExt.fstHom (CommRingCat.of R) R R) w l
    rw [hone] at h
    have h' := h.symm
    rw [VectorBilinearCoordinate.Coordinates.center_one, Pi.zero_apply] at h'
    exact h'.trans (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a : Fin d → R, ∀ i,
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom (cw.vec i) = TrivSqZeroExt.inr (a i) :=
    ⟨fun i => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom (cw.vec i)).snd,
      fun i => TrivSqZeroExt.ext ((hfv i).trans (TrivSqZeroExt.fst_inr _ _).symm)
        (TrivSqZeroExt.snd_inr _ _).symm⟩
  obtain ⟨b, hb'⟩ : ∃ b : Fin m → R, ∀ l,
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom (cw.center l) = TrivSqZeroExt.inr (b l) :=
    ⟨fun l => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom (cw.center l)).snd,
      fun l => TrivSqZeroExt.ext ((hfc l).trans (TrivSqZeroExt.fst_inr _ _).symm)
        (TrivSqZeroExt.snd_inr _ _).symm⟩
  have hcw : cw = ⟨fun i => epsSection R (a i), fun l => epsSection R (b l)⟩ := by
    apply VectorBilinearCoordinate.Coordinates.ext
    · funext i
      refine (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))) _).symm.trans ?_
      exact congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv.hom (ha i)
    · funext l
      refine (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))) _).symm.trans ?_
      exact congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv.hom (hb' l)
  have hw : w = D.epsPoint a b := by
    rw [epsPoint, ← hcw]
    exact ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (dualTest R)).symm_apply_apply
      w).symm
  have hlie : Lie.affineBaseChangeEquiv R K D.group (DualNumber K)
      ((Additive.toMul ((D.model he he' hb).lieMap X)).val ≫
        (D.model he he' hb).genericIso.inv.hom.hom) =
      Lie.affineMap D.group (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId R K))
        (D.epsPoint a b) := by
    rw [← hw]
    exact (D.model he he' hb).affineBaseChangeEquiv_lieMap X
  refine ⟨a, b, ?_⟩
  have h1 := D.basePointsEquiv_genericIso he he' hb (dualTest K)
    ((Additive.toMul ((D.model he he' hb).lieMap X)).val ≫
      (D.model he he' hb).genericIso.inv.hom.hom)
  have h1' := (congrArg (basePointsEquiv he he' hb (dualTest K))
    (D.genericIso_inv_hom he he' hb (Additive.toMul ((D.model he he' hb).lieMap X)).val)).symm.trans h1
  rw [genericPointsEquiv_apply] at h1'
  refine h1'.trans ((congrArg (D.quadEquiv (dualTest K)) ?_).trans
    (D.quadEquiv_epsSection (fun i => algebraMap R K (a i)) (fun l => algebraMap R K (b l))))
  apply VectorBilinearCoordinate.Coordinates.ext
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _ =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _
    refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      (D.vec_pointsEquiv_affineBaseChangeEquiv _ l).symm).trans ?_
    refine (congrArg (fun p => (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
        (dualTestOver (R := R) (K := K)) p).vec l)) hlie).trans ?_
    refine (D.vec_pointsEquiv_affineMap_epsPoint a b l).trans ?_
    exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))) _).symm
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _ =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom _
    refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      (D.center_pointsEquiv_affineBaseChangeEquiv _ l).symm).trans ?_
    refine (congrArg (fun p => (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
        (dualTestOver (R := R) (K := K)) p).center l)) hlie).trans ?_
    refine (D.center_pointsEquiv_affineMap_epsPoint a b l).trans ?_
    exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))) _).symm

include he he' hb in
/-- **The Lie lattice of the adapted model in chart coordinates.** A tangent vector of `U_K` lies
in the Lie lattice of `D.model` exactly when its chart coordinates over `K[ε]` are
`(ε B_V a, ε B_W b)` for integral vectors `a` and `b`. -/
theorem mem_lieLattice_iff (Y : GenericLie R (GaloisPointComparison.baseChanged k K U)) :
    Y ∈ (D.model he he' hb).lieLattice ↔
      ∃ (a : Fin d → R) (b : Fin m → R),
        basePointsEquiv he he' hb (dualTest K) (Additive.toMul Y).val =
          ⟨fun i => epsSection K (VectorBilinearCoordinate.matrixVec
              (fun i j => (D.BV : Matrix (Fin d) (Fin d) K) i j) (fun i => algebraMap R K (a i)) i),
            fun l => epsSection K (VectorBilinearCoordinate.matrixVec
              (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j)
                (fun l => algebraMap R K (b l)) l)⟩ :=
  ⟨D.exists_basePointsEquiv_eq_of_mem_lieLattice he he' hb Y,
    fun ⟨a, b, h⟩ => D.mem_lieLattice_of_basePointsEquiv_eq he he' hb Y a b h⟩

end AdaptedChart

end LieLattice

end Lie

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
