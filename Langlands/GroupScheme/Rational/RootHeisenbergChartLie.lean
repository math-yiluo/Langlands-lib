import Langlands.GroupScheme.Rational.RootHeisenbergModelComparison

/-! # The Lie algebra of a multipliable root group in chart coordinates

Let `N` be a Heisenberg normal form of a multipliable root group `U` over a field `k`, with
natural vector coordinates in which the cocycle is bilinear. This module identifies the Lie
algebra of `U` with `kᵈ × kᵐ` through the first-order chart coordinates: `lieOf v c` is the
tangent vector with chart coordinates `(ε v, ε c)`, these tangent vectors are additive in
`(v, c)`, and every tangent vector is one of them. It also records the chart coordinates of the
differential of the inclusion of the doubled root group and of the rational points with
vanishing vector coordinate.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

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
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

section Points

include he he' hb

/-- The chart point with chart coordinates `(0, w)` is `incl(w)`. -/
theorem chartEquiv_zero_vec (T : Over (Spec (CommRingCat.of k))) (w : T ⟶ U₂.X) :
    N.chartEquiv he he' hb T ⟨0, (e' T w).toAdd⟩ = w ≫ N.inclusion.hom.hom := by
  rw [chartEquiv_apply, testChartPoint]
  change ((e' T).symm (Multiplicative.ofAdd (e' T w).toAdd) ≫ N.inclusion.hom.hom) *
    ((e T).symm (Multiplicative.ofAdd 0) ≫ N.sec) = _
  rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, ofAdd_zero, map_one, N.one_sec, mul_one]

/-- The quotient map reads the vector chart coordinate. -/
theorem chartEquiv_comp_q (T : Over (Spec (CommRingCat.of k)))
    (p : VectorBilinearCoordinate.Coordinates (N.chartCoeff (e := e) (e' := e') T)) :
    N.chartEquiv he he' hb T p ≫ C.q.hom.hom = (e T).symm (Multiplicative.ofAdd p.vec) := by
  rw [chartEquiv_apply, N.testChartPoint_comp_q]

/-- The vector chart coordinates of rational points are additive. -/
theorem ratVec_mul (g h : rationalPoints U) :
    ratVec he he' hb (g * h) = ratVec he he' hb g + ratVec he he' hb h := by
  funext l
  simp only [ratVec, map_mul, VectorBilinearCoordinate.Coordinates.vec_mul, Pi.add_apply,
    map_add]

/-- A rational point of `U` has vanishing vector chart coordinates exactly when its image in
the quotient `U / U₂` is trivial. -/
theorem ratVec_eq_zero_iff (g : rationalPoints U) :
    ratVec he he' hb g = 0 ↔ g ≫ C.q.hom.hom = 1 := by
  obtain ⟨p, rfl⟩ := (N.chartEquiv he he' hb (Over.mk (𝟙 _))).surjective g
  rw [chartEquiv_comp_q he he' hb]
  have hv : ratVec he he' hb (N.chartEquiv he he' hb (Over.mk (𝟙 _)) p) =
      fun l => (Scheme.ΓSpecIso (CommRingCat.of k)).hom (p.vec l) := by
    funext l
    simp only [ratVec, MulEquiv.symm_apply_apply]
  rw [hv]
  constructor
  · intro h
    have hp : p.vec = 0 := by
      funext l
      exact (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
        ((congrFun h l).trans (map_zero _).symm)
    rw [hp, ofAdd_zero, map_one]
  · intro h
    have hp : p.vec = 0 := by
      have h' := congrArg (fun x => (e (Over.mk (𝟙 _)) x).toAdd) h
      simpa only [MulEquiv.apply_symm_apply, toAdd_ofAdd, map_one, toAdd_one] using h'
    funext l
    rw [hp]
    simp

omit he he' hb in
/-- Rational vector coordinates of a rational point of `U₂`, read in `k`. -/
def ratVecU₂ (w : rationalPoints U₂) : Fin m → k :=
  fun l => (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((e' (Over.mk (𝟙 _)) w).toAdd l)

/-- The chart coordinates of `incl(w)` for a rational point `w` of `U₂`. -/
theorem ratVec_inclusion (w : rationalPoints U₂) :
    ratVec he he' hb (w ≫ N.inclusion.hom.hom) = 0 := by
  rw [← chartEquiv_zero_vec he he' hb]
  funext l
  simp only [ratVec, MulEquiv.symm_apply_apply, Pi.zero_apply, map_zero]

theorem ratCenter_inclusion (w : rationalPoints U₂) :
    ratCenter he he' hb (w ≫ N.inclusion.hom.hom) = ratVecU₂ (e' := e') w := by
  rw [← chartEquiv_zero_vec he he' hb]
  funext l
  simp only [ratCenter, ratVecU₂, MulEquiv.symm_apply_apply]

end Points

section LieVectors

include he he' hb

/-- The first-order point of `U` with chart coordinates `(ε v, ε c)`. -/
def liePoint (v : Fin d → k) (c : Fin m → k) : Lie.AffinePoints U (DualNumber k) :=
  N.chartEquiv he he' hb (dualTest k) ⟨fun l => epsSection k (v l), fun l => epsSection k (c l)⟩

omit he he' hb in
theorem ΓSpecIso_hom_fstHom_appTop (z : Γ(Spec (CommRingCat.of (DualNumber k)), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((Spec.map (CommRingCat.ofHom (R := DualNumber k)
      (S := k) (TrivSqZeroExt.fstHom (CommRingCat.of k) k k).toRingHom)).appTop z) =
        ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom z).fst :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (R := DualNumber k)
    (S := k) (TrivSqZeroExt.fstHom (CommRingCat.of k) k k).toRingHom)) z

/-- The first-order points with chart coordinates `(ε v, ε c)` reduce to the identity. -/
theorem reduction_liePoint (v : Fin d → k) (c : Fin m → k) :
    Lie.reduction U (liePoint he he' hb v c) = 1 := by
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    (TrivSqZeroExt.fstHom (CommRingCat.of k) k k)).op ≫ liePoint he he' hb v c = 1
  apply (N.chartEquiv he he' hb _).symm.injective
  rw [liePoint, chartEquiv_symm_comp he he' hb, map_one]
  apply VectorBilinearCoordinate.Coordinates.ext
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((Spec.map (CommRingCat.ofHom (R := DualNumber k)
      (S := k) (TrivSqZeroExt.fstHom (CommRingCat.of k) k k).toRingHom)).appTop
        (epsSection k (v l))) = (Scheme.ΓSpecIso (CommRingCat.of k)).hom 0
    exact (ΓSpecIso_hom_fstHom_appTop (epsSection k (v l))).trans
      ((congrArg TrivSqZeroExt.fst (ΓSpecIso_hom_epsSection k (v l))).trans
        ((TrivSqZeroExt.fst_inr _ _).trans (map_zero _).symm))
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((Spec.map (CommRingCat.ofHom (R := DualNumber k)
      (S := k) (TrivSqZeroExt.fstHom (CommRingCat.of k) k k).toRingHom)).appTop
        (epsSection k (c l))) = (Scheme.ΓSpecIso (CommRingCat.of k)).hom 0
    exact (ΓSpecIso_hom_fstHom_appTop (epsSection k (c l))).trans
      ((congrArg TrivSqZeroExt.fst (ΓSpecIso_hom_epsSection k (c l))).trans
        ((TrivSqZeroExt.fst_inr _ _).trans (map_zero _).symm))

/-- **The tangent vector of `U` with chart coordinates `(ε v, ε c)`.** -/
def lieOf (R' : Type u) (v : Fin d → k) (c : Fin m → k) : GenericLie R' U :=
  Additive.ofMul ⟨liePoint he he' hb v c, reduction_liePoint he he' hb v c⟩

theorem lieVec_lieOf (R' : Type u) (v : Fin d → k) (c : Fin m → k) :
    lieVec he he' hb (lieOf he he' hb R' v c) = v := by
  funext l
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    (((N.chartEquiv he he' hb (dualTest k)).symm (liePoint he he' hb v c)).vec l)).snd = v l
  rw [liePoint, MulEquiv.symm_apply_apply]
  exact congrArg TrivSqZeroExt.snd (ΓSpecIso_hom_epsSection k (v l))

theorem lieCenter_lieOf (R' : Type u) (v : Fin d → k) (c : Fin m → k) :
    lieCenter he he' hb (lieOf he he' hb R' v c) = c := by
  funext l
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    (((N.chartEquiv he he' hb (dualTest k)).symm (liePoint he he' hb v c)).center l)).snd = c l
  rw [liePoint, MulEquiv.symm_apply_apply]
  exact congrArg TrivSqZeroExt.snd (ΓSpecIso_hom_epsSection k (c l))

/-- The chart coordinates of a first-order point reducing to the identity have no constant
term. -/
theorem fst_chartEquiv_symm_vec (w : Lie.AffinePoints U (DualNumber k))
    (hw : Lie.reduction U w = 1) (l : Fin d) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
      (((N.chartEquiv he he' hb (dualTest k)).symm w).vec l)).fst = 0 := by
  have h := chartVec_affineMap he he' hb (TrivSqZeroExt.fstHom (CommRingCat.of k) k k) w l
  have hred : Lie.affineMap U (TrivSqZeroExt.fstHom (CommRingCat.of k) k k) w = 1 := hw
  rw [hred, map_one] at h
  have h' := h.symm
  rw [VectorBilinearCoordinate.Coordinates.vec_one, Pi.zero_apply] at h'
  exact h'.trans (map_zero _)

theorem fst_chartEquiv_symm_center (w : Lie.AffinePoints U (DualNumber k))
    (hw : Lie.reduction U w = 1) (l : Fin m) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
      (((N.chartEquiv he he' hb (dualTest k)).symm w).center l)).fst = 0 := by
  have h := chartCenter_affineMap he he' hb (TrivSqZeroExt.fstHom (CommRingCat.of k) k k) w l
  have hred : Lie.affineMap U (TrivSqZeroExt.fstHom (CommRingCat.of k) k k) w = 1 := hw
  rw [hred, map_one] at h
  have h' := h.symm
  rw [VectorBilinearCoordinate.Coordinates.center_one, Pi.zero_apply] at h'
  exact h'.trans (map_zero _)

/-- **Tangent vectors are determined by their chart coordinates.** -/
theorem lie_ext {R' : Type u} {X Y : GenericLie R' U}
    (hv : lieVec he he' hb X = lieVec he he' hb Y)
    (hc : lieCenter he he' hb X = lieCenter he he' hb Y) : X = Y := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (N.chartEquiv he he' hb (dualTest k)).symm.injective
  apply VectorBilinearCoordinate.Coordinates.ext
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).commRingCatIsoToRingEquiv.injective
    exact TrivSqZeroExt.ext
      ((fst_chartEquiv_symm_vec he he' hb _ (Additive.toMul X).property l).trans
        (fst_chartEquiv_symm_vec he he' hb _ (Additive.toMul Y).property l).symm)
      (congrFun hv l)
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).commRingCatIsoToRingEquiv.injective
    exact TrivSqZeroExt.ext
      ((fst_chartEquiv_symm_center he he' hb _ (Additive.toMul X).property l).trans
        (fst_chartEquiv_symm_center he he' hb _ (Additive.toMul Y).property l).symm)
      (congrFun hc l)

omit he he' hb in
theorem dualNumber_mul_eq_zero {x y : DualNumber k} (hx : x.fst = 0) (hy : y.fst = 0) :
    x * y = 0 := by
  ext <;> simp [hx, hy]

omit he he' hb in
/-- The global sections of `Spec A[ε]` read in `A[ε]`. -/
def dualRead (A : Type u) [CommRing A] : Γ((dualTest A).left, ⊤) →+* DualNumber A :=
  (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom.hom

/-- The first-order vector chart coordinates of products of first-order points. -/
theorem snd_chartEquiv_symm_vec_mul (w w' : Lie.AffinePoints U (DualNumber k)) (l : Fin d) :
    (dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm (w * w')).vec l)).snd =
      (dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm w).vec l)).snd +
      (dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm w').vec l)).snd := by
  rw [map_mul, VectorBilinearCoordinate.Coordinates.vec_mul, Pi.add_apply, map_add,
    TrivSqZeroExt.snd_add]

/-- The first-order central chart coordinates of products of first-order points reducing to
the identity: the cocycle has no first-order term. -/
theorem snd_chartEquiv_symm_center_mul (w w' : Lie.AffinePoints U (DualNumber k))
    (hw : Lie.reduction U w = 1) (hw' : Lie.reduction U w' = 1) (l : Fin m) :
    (dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm (w * w')).center l)).snd =
      (dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm w).center l)).snd +
      (dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm w').center l)).snd := by
  rw [map_mul, VectorBilinearCoordinate.Coordinates.center_mul, Pi.add_apply, Pi.add_apply,
    map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add]
  have hform : dualRead k
      (VectorBilinearCoordinate.form (N.chartCoeff (e := e) (e' := e') (dualTest k))
        ((N.chartEquiv he he' hb (dualTest k)).symm w).vec
        ((N.chartEquiv he he' hb (dualTest k)).symm w').vec l) = 0 := by
    simp only [VectorBilinearCoordinate.form, map_sum, map_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    rw [mul_assoc, dualNumber_mul_eq_zero
      (x := dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm w).vec i))
      (y := dualRead k (((N.chartEquiv he he' hb (dualTest k)).symm w').vec i'))
      (fst_chartEquiv_symm_vec he he' hb _ hw i) (fst_chartEquiv_symm_vec he he' hb _ hw' i'),
      mul_zero]
  rw [hform, TrivSqZeroExt.snd_zero, add_zero]

variable [IsAffineHom U.X.hom]

/-- The first-order vector chart coordinates are additive. -/
theorem lieVec_add {R' : Type u} (X Y : GenericLie R' U) :
    lieVec he he' hb (X + Y) = lieVec he he' hb X + lieVec he he' hb Y :=
  funext fun l => snd_chartEquiv_symm_vec_mul he he' hb _ _ l

/-- The first-order central chart coordinates are additive. -/
theorem lieCenter_add {R' : Type u} (X Y : GenericLie R' U) :
    lieCenter he he' hb (X + Y) = lieCenter he he' hb X + lieCenter he he' hb Y :=
  funext fun l => snd_chartEquiv_symm_center_mul he he' hb _ _ (Additive.toMul X).property
    (Additive.toMul Y).property l

/-- **The chart tangent vectors are additive.** -/
theorem lieOf_add (R' : Type u) (v v' : Fin d → k) (c c' : Fin m → k) :
    lieOf he he' hb R' (v + v') (c + c') = lieOf he he' hb R' v c + lieOf he he' hb R' v' c' :=
  lie_ext he he' hb
    (by rw [lieVec_add, lieVec_lieOf, lieVec_lieOf, lieVec_lieOf])
    (by rw [lieCenter_add, lieCenter_lieOf, lieCenter_lieOf, lieCenter_lieOf])

omit [IsAffineHom U.X.hom] in
/-- Every tangent vector is the chart tangent vector of its chart coordinates. -/
theorem lieOf_lieVec_lieCenter {R' : Type u} (X : GenericLie R' U) :
    lieOf he he' hb R' (lieVec he he' hb X) (lieCenter he he' hb X) = X :=
  lie_ext he he' hb (lieVec_lieOf he he' hb R' _ _) (lieCenter_lieOf he he' hb R' _ _)

variable [IsAffineHom U₂.X.hom]

/-- The differential of the inclusion of the doubled root group has vanishing vector chart
coordinates. -/
theorem lieVec_map_inclusion {R' : Type u} [CommRing R'] [Algebra R' k]
    (Z : GenericLie R' U₂) : lieVec he he' hb (GenericLie.map R' N.inclusion Z) = 0 := by
  funext l
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    (((N.chartEquiv he he' hb (dualTest k)).symm
      ((Additive.toMul Z).val ≫ N.inclusion.hom.hom)).vec l)).snd = 0
  rw [← chartEquiv_zero_vec he he' hb, MulEquiv.symm_apply_apply]
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom 0).snd = 0
  rw [map_zero, TrivSqZeroExt.snd_zero]

/-- The differential of the inclusion of the doubled root group has central chart coordinates
the vector Lie coordinates on the doubled root group. -/
theorem lieCenter_map_inclusion {R' : Type u} [CommRing R'] [Algebra R' k]
    (Z : GenericLie R' U₂) :
    lieCenter he he' hb (GenericLie.map R' N.inclusion Z) =
      vectorLieCoordinates e' he' (CommAlgCat.of k k) (GenericLie.equiv R' U₂ Z) := by
  funext l
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    (((N.chartEquiv he he' hb (dualTest k)).symm
      ((Additive.toMul Z).val ≫ N.inclusion.hom.hom)).center l)).snd = _
  rw [← chartEquiv_zero_vec he he' hb, MulEquiv.symm_apply_apply]
  rfl

end LieVectors

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
