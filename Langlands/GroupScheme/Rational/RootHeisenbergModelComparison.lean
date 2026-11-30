import Langlands.GroupScheme.Rational.RootHeisenbergChartRational
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent

/-! # Smooth models of a multipliable root group with an adapted extension

Let `M` be a smooth model over `R` of a multipliable root group `U` over its fraction field `k`,
and let `(A, L)` extend `(R, k)` with `A ∩ k = R`, over which homomorphisms of generic fibres
preserving integral points extend to smooth models. If the integral points over `A` of the base
change of `M` are those of the model of adapted chart data `D`, this module describes the Lie
lattice of `M` and its integral points with vanishing vector coordinates in the chart
coordinates of `U` over `k`.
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

theorem ΓSpecIso_hom_epsSection (L : Type u) [CommRing L] (z : L) :
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom (epsSection L z) =
      TrivSqZeroExt.inr z :=
  Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))) _

section FirstOrder

variable (L : Type u) [Field L] [Algebra k L]

local instance comparisonBaseChangedAffine [IsAffineHom U.X.hom] :
    IsAffineHom (GaloisPointComparison.baseChanged k L U).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd U.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap k L))))
  infer_instance

include he he' hb

/-- Chart coordinates of points of `U_L` are natural in the coefficient algebra. -/
theorem basePointsEquiv_vec_affineMap {A B : Type u} [CommRing A] [Algebra L A] [CommRing B]
    [Algebra L B] (f : A →ₐ[L] B)
    (w : Lie.AffinePoints (GaloisPointComparison.baseChanged k L U) A) (l : Fin d) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom ((basePointsEquiv he he' hb
        ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) B)))
          (Lie.affineMap _ f w)).vec l) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ((basePointsEquiv he he' hb
        ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) A))) w).vec l)) := by
  rw [Lie.affineMap_apply, basePointsEquiv_naturality he he' hb]
  exact congrArg (fun q => q.hom ((basePointsEquiv he he' hb
    ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) A))) w).vec l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

theorem basePointsEquiv_center_affineMap {A B : Type u} [CommRing A] [Algebra L A] [CommRing B]
    [Algebra L B] (f : A →ₐ[L] B)
    (w : Lie.AffinePoints (GaloisPointComparison.baseChanged k L U) A) (l : Fin m) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom ((basePointsEquiv he he' hb
        ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) B)))
          (Lie.affineMap _ f w)).center l) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ((basePointsEquiv he he' hb
        ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) A))) w).center
          l)) := by
  rw [Lie.affineMap_apply, basePointsEquiv_naturality he he' hb]
  exact congrArg (fun q => q.hom ((basePointsEquiv he he' hb
    ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) A))) w).center l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

/-- The chart coordinates of a tangent vector of `U_L` have no constant term. -/
theorem fst_basePointsEquiv_vec {S' : Type u}
    (Y : GenericLie S' (GaloisPointComparison.baseChanged k L U)) (l : Fin d) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom
      ((basePointsEquiv he he' hb (dualTest L) (Additive.toMul Y).val).vec l)).fst = 0 := by
  have hred : Lie.reduction (GaloisPointComparison.baseChanged k L U) (Additive.toMul Y).val = 1 :=
    (Additive.toMul Y).property
  have hone : basePointsEquiv he he' hb
      ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) L)))
      (Lie.affineMap _ (TrivSqZeroExt.fstHom (CommRingCat.of L) L L) (Additive.toMul Y).val) =
        1 := by
    change basePointsEquiv he he' hb _
      (Lie.reduction (GaloisPointComparison.baseChanged k L U) (Additive.toMul Y).val) = 1
    rw [hred, map_one]
  have h := basePointsEquiv_vec_affineMap he he' hb L
    (TrivSqZeroExt.fstHom (CommRingCat.of L) L L) (Additive.toMul Y).val l
  rw [hone] at h
  have h' := h.symm
  rw [VectorBilinearCoordinate.Coordinates.vec_one, Pi.zero_apply] at h'
  exact h'.trans (map_zero _)

theorem fst_basePointsEquiv_center {S' : Type u}
    (Y : GenericLie S' (GaloisPointComparison.baseChanged k L U)) (l : Fin m) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom
      ((basePointsEquiv he he' hb (dualTest L) (Additive.toMul Y).val).center l)).fst = 0 := by
  have hred : Lie.reduction (GaloisPointComparison.baseChanged k L U) (Additive.toMul Y).val = 1 :=
    (Additive.toMul Y).property
  have hone : basePointsEquiv he he' hb
      ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of (CommRingCat.of L) L)))
      (Lie.affineMap _ (TrivSqZeroExt.fstHom (CommRingCat.of L) L L) (Additive.toMul Y).val) =
        1 := by
    change basePointsEquiv he he' hb _
      (Lie.reduction (GaloisPointComparison.baseChanged k L U) (Additive.toMul Y).val) = 1
    rw [hred, map_one]
  have h := basePointsEquiv_center_affineMap he he' hb L
    (TrivSqZeroExt.fstHom (CommRingCat.of L) L L) (Additive.toMul Y).val l
  rw [hone] at h
  have h' := h.symm
  rw [VectorBilinearCoordinate.Coordinates.center_one, Pi.zero_apply] at h'
  exact h'.trans (map_zero _)

/-- A tangent vector of `U_L` has first-order chart coordinates `(ε v, ε w)` exactly when its
first-order chart coordinates read in `L` are `v` and `w`. -/
theorem basePointsEquiv_dualTest_eq_iff {S' : Type u}
    (Y : GenericLie S' (GaloisPointComparison.baseChanged k L U)) (v : Fin d → L)
    (w : Fin m → L) :
    basePointsEquiv he he' hb (dualTest L) (Additive.toMul Y).val =
        ⟨fun l => epsSection L (v l), fun l => epsSection L (w l)⟩ ↔
      genericLieVec he he' hb L Y = v ∧ genericLieCenter he he' hb L Y = w := by
  constructor
  · intro h
    refine ⟨funext fun l => ?_, funext fun l => ?_⟩
    · change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom
        ((basePointsEquiv he he' hb (dualTest L) (Additive.toMul Y).val).vec l)).snd = v l
      rw [h]
      exact congrArg TrivSqZeroExt.snd (ΓSpecIso_hom_epsSection L (v l))
    · change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom
        ((basePointsEquiv he he' hb (dualTest L) (Additive.toMul Y).val).center l)).snd = w l
      rw [h]
      exact congrArg TrivSqZeroExt.snd (ΓSpecIso_hom_epsSection L (w l))
  · rintro ⟨hv, hw⟩
    apply VectorBilinearCoordinate.Coordinates.ext
    · funext l
      apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).commRingCatIsoToRingEquiv.injective
      change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom _ =
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom (epsSection L (v l))
      rw [ΓSpecIso_hom_epsSection L]
      exact TrivSqZeroExt.ext ((fst_basePointsEquiv_vec he he' hb L Y l).trans
        (TrivSqZeroExt.fst_inr _ _).symm) ((congrFun hv l).trans (TrivSqZeroExt.snd_inr _ _).symm)
    · funext l
      apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).commRingCatIsoToRingEquiv.injective
      change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom _ =
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom (epsSection L (w l))
      rw [ΓSpecIso_hom_epsSection L]
      exact TrivSqZeroExt.ext ((fst_basePointsEquiv_center he he' hb L Y l).trans
        (TrivSqZeroExt.fst_inr _ _).symm) ((congrFun hw l).trans (TrivSqZeroExt.snd_inr _ _).symm)

end FirstOrder

section Comparison

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]
  (A L : Type u) [CommRing A] [IsDomain A] [Field L] [Algebra R A] [Algebra A L]
  [IsFractionRing A L] [Algebra k L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R k L]
  [IsAffineHom U.X.hom]

include he he' hb

/-- **The Lie lattice of a smooth model of a multipliable root group in chart coordinates.**
If the integral points over `A` of the base change of a smooth model `M` of `U` are those of
the model of adapted chart data `D`, a tangent vector of `U` lies in the Lie lattice of `M`
exactly when its first-order chart coordinates, extended to `L`, are `B_V a` and `B_W b` for
integral vectors `a` and `b`. -/
theorem mem_lieLattice_iff_lieVec
    (hintersection : ∀ x : k,
      algebraMap k L x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap R k))
    (hext : IntegralModel.HasSmoothHomExtension (R := A) (L := L))
    (M : IntegralModel R k U) (hM : M.IsSmooth) (D : N.AdaptedChart e e' A L)
    (hpts : (M.baseChange A L).integralPoints = (D.model he he' hb).integralPoints)
    (X : GenericLie R U) :
    X ∈ M.lieLattice ↔ ∃ (a : Fin d → A) (b : Fin m → A),
      (fun l => algebraMap k L (lieVec he he' hb X l)) = VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BV : Matrix (Fin d) (Fin d) L) i j) (fun i => algebraMap A L (a i)) ∧
        (fun l => algebraMap k L (lieCenter he he' hb X l)) = VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BW : Matrix (Fin m) (Fin m) L) i j) (fun l => algebraMap A L (b l)) := by
  have hLie : (M.baseChange A L).lieLattice = (D.model he he' hb).lieLattice :=
    IntegralModel.lieLattice_eq_of_integralPoints_eq hext (M.isSmooth_baseChange A L hM)
      (D.model_isSmooth he he' hb) hpts
  have key : X ∈ M.lieLattice ↔
      GenericLie.baseChangeMap R A L U X ∈ (D.model he he' hb).lieLattice := by
    rw [← hLie]
    exact ⟨M.baseChangeMap_mem_lieLattice A L,
      M.mem_lieLattice_of_baseChangeMap_mem_of_range_iff A L hintersection X⟩
  rw [key, D.mem_lieLattice_iff he he' hb]
  refine exists_congr fun a' => exists_congr fun b' => ?_
  rw [basePointsEquiv_dualTest_eq_iff he he' hb L, genericLieVec_baseChangeMap,
    genericLieCenter_baseChangeMap]

omit [IsAffineHom U.X.hom] in
/-- **Integral points of a smooth model of a multipliable root group in chart coordinates.** -/
theorem mem_integralPoints_iff_ratVec
    (hintersection : ∀ x : k,
      algebraMap k L x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap R k))
    (M : IntegralModel R k U) (D : N.AdaptedChart e e' A L)
    (hpts : (M.baseChange A L).integralPoints = (D.model he he' hb).integralPoints)
    (g : rationalPoints U) :
    g ∈ M.integralPoints ↔ ∃ (a : Fin d → A) (b : Fin m → A),
      (fun l => algebraMap k L (ratVec he he' hb g l)) = VectorBilinearCoordinate.matrixVec
          (fun i j => (D.BV : Matrix (Fin d) (Fin d) L) i j) (fun i => algebraMap A L (a i)) ∧
        (fun l => algebraMap k L (ratCenter he he' hb g l)) = VectorBilinearCoordinate.matrixVec
            (fun i j => (D.BW : Matrix (Fin m) (Fin m) L) i j) (fun l => algebraMap A L (b l)) +
          VectorBilinearCoordinate.quad D.q (fun i => algebraMap A L (a i)) := by
  rw [← M.mem_integralPoints_rationalExtend_iff A L hintersection g, hpts,
    D.mem_integralPoints_iff he he' hb, chartVec_rationalExtend he he' hb,
    chartCenter_rationalExtend he he' hb]

omit he he' hb in
/-- An invertible matrix has trivial kernel on row vectors. -/
theorem eq_zero_of_matrixVec_eq_zero {n : ℕ} (B : (Matrix (Fin n) (Fin n) L)ˣ) {x : Fin n → L}
    (hx : VectorBilinearCoordinate.matrixVec (fun i j => (B : Matrix (Fin n) (Fin n) L) i j) x =
      0) : x = 0 := by
  have h := matrixVec_map_inv_matrixVec_map L (RingHom.id L) B x
  simp only [RingHom.id_apply] at h
  rw [hx, VectorBilinearCoordinate.matrixVec_zero] at h
  exact h.symm

omit [IsAffineHom U.X.hom] in
/-- **Integral points of a smooth model in the doubled root group.** A rational point of `U`
with vanishing vector chart coordinates is an integral point of `M` exactly when its central
chart coordinates, extended to `L`, are `B_W b` for an integral vector `b`. -/
theorem mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero
    (hintersection : ∀ x : k,
      algebraMap k L x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap R k))
    (M : IntegralModel R k U) (D : N.AdaptedChart e e' A L)
    (hpts : (M.baseChange A L).integralPoints = (D.model he he' hb).integralPoints)
    (g : rationalPoints U) (hg : ratVec he he' hb g = 0) :
    g ∈ M.integralPoints ↔ ∃ b : Fin m → A,
      (fun l => algebraMap k L (ratCenter he he' hb g l)) = VectorBilinearCoordinate.matrixVec
        (fun i j => (D.BW : Matrix (Fin m) (Fin m) L) i j) (fun l => algebraMap A L (b l)) := by
  rw [mem_integralPoints_iff_ratVec he he' hb A L hintersection M D hpts g, hg]
  have h0 : (fun l => algebraMap k L ((0 : Fin d → k) l)) = 0 := by
    funext l
    simp
  constructor
  · rintro ⟨a, b, hv, hc⟩
    rw [h0] at hv
    have ha := eq_zero_of_matrixVec_eq_zero L D.BV hv.symm
    refine ⟨b, ?_⟩
    rw [hc, ha]
    simp [VectorBilinearCoordinate.quad]
  · rintro ⟨b, hb'⟩
    refine ⟨0, b, ?_, ?_⟩
    · rw [h0]
      have hz : (fun i => algebraMap A L ((0 : Fin d → A) i)) = 0 := by
        funext i
        simp
      rw [hz]
      exact (VectorBilinearCoordinate.matrixVec_zero
        (fun i j => (D.BV : Matrix (Fin d) (Fin d) L) i j)).symm
    · rw [hb']
      have hq : VectorBilinearCoordinate.quad D.q (fun i => algebraMap A L ((0 : Fin d → A) i)) =
          0 := by
        simp only [Pi.zero_apply, map_zero]
        exact VectorBilinearCoordinate.form_zero_left _ _
      rw [hq, add_zero]

end Comparison

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
