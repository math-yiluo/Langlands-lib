import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationApproximation
import Langlands.GroupScheme.FiniteAlgebraUnitsSplitting
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.Shimura.Unitary.CentralExchangeSplitting

/-!
# Reductivity of the similitude group

Over the quadratic center, its two embeddings give complementary idempotents that
the involution exchanges. Projection to the first factor and the multiplier identify
the resulting group scheme with the product of the algebra unit group and `Gm`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open _root_.Algebra
open NumberField hiding FinitePlace
open Langlands.GroupScheme Langlands.Shimura
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k M B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]

private def centerEvaluation :
    (M ⊗[k] M) →ₐ[M] M × M :=
  (Algebra.TensorProduct.lift (AlgHom.id M M) (AlgHom.id k M) (fun _ _ => Commute.all _ _)).prod
    (Algebra.TensorProduct.lift (AlgHom.id M M) (cmConjugation k M).toAlgHom
      (fun _ _ => Commute.all _ _))

private theorem centerEvaluation_bijective :
    Function.Bijective (centerEvaluation (k := k) (M := M)) := by
  let d := centerEvaluation (k := k) (M := M)
  have hdim : Module.finrank M (M ⊗[k] M) = Module.finrank M (M × M) := by
    rw [Module.finrank_baseChange, IsQuadraticExtension.finrank_eq_two, Module.finrank_prod]
    simp
  have hsurj : Function.Surjective d := by
    obtain ⟨u, hu⟩ : ∃ u, cmConjugation k M u ≠ u := by
      by_contra! h
      exact cmConjugation_ne_one k M (AlgEquiv.ext h)
    rintro ⟨a, b⟩
    let t := (b - a) / (cmConjugation k M u - u)
    have ht : t * (cmConjugation k M u - u) = b - a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
    refine ⟨a ⊗ₜ[k] (1 : M) + t ⊗ₜ[k] u - (t * u) ⊗ₜ[k] (1 : M), ?_⟩
    rw [map_sub, map_add]
    apply Prod.ext
    · change a * 1 + t * u - (t * u) * 1 = a
      simp
    · change a * cmConjugation k M 1 + t * cmConjugation k M u -
          (t * u) * cmConjugation k M 1 = b
      rw [map_one, mul_one, mul_one, add_sub_assoc, ← mul_sub, ht, add_sub_cancel]
  have hinj : Function.Injective d.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := d.toLinearMap) hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

private def centerSplit : (M ⊗[k] M) ≃ₐ[M] M × M :=
  AlgEquiv.ofBijective centerEvaluation centerEvaluation_bijective

private theorem centerSplit_conjugation (z : M ⊗[k] M) :
    centerSplit ((Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[M] M)
      (cmConjugation k M)) z) = (centerSplit z).swap := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      change (x * cmConjugation k M y, x * cmConjugation k M (cmConjugation k M y)) =
        (x * cmConjugation k M y, x * y)
      rw [cmConjugation_involutive]
  | add x y hx hy =>
      simp only [map_add, hx, hy]
      rfl

attribute [local instance] unitaryExtendedCenterAlgebra

private def splitProjection : (M ⊗[k] B) →ₐ[M] B :=
  Algebra.TensorProduct.lift (Algebra.ofId M B) (AlgHom.id k B)
    (fun x y => Algebra.commutes x y)

private theorem splitProjection_center (z : M ⊗[k] M) :
    splitProjection (algebraMap (M ⊗[k] M) (M ⊗[k] B) z) = algebraMap M B (centerSplit z).1 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      rw [unitaryExtendedCenterAlgebra_tmul]
      exact (map_mul (algebraMap M B) x y).symm
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private def splitIdempotent : M ⊗[k] M :=
  centerSplit.symm (1, 0)

private def splitIdempotentImage : M ⊗[k] B :=
  algebraMap (M ⊗[k] M) (M ⊗[k] B) splitIdempotent

private theorem splitIdempotentImage_mul :
    (splitIdempotentImage : M ⊗[k] B) * splitIdempotentImage = splitIdempotentImage := by
  rw [splitIdempotentImage, ← map_mul]
  congr 1
  apply centerSplit.injective
  simp [splitIdempotent, Prod.mul_def]

private theorem splitIdempotentImage_commutes (x : M ⊗[k] B) :
    splitIdempotentImage * x = x * splitIdempotentImage :=
  Algebra.commutes _ _

private theorem splitIdempotentImage_conjugation (s : SecondKindInvolution k M B) :
    (s.involution.baseChange M) splitIdempotentImage = 1 - splitIdempotentImage := by
  rw [splitIdempotentImage, unitaryExtendedCenter_conjugation, ← map_one
    (algebraMap (M ⊗[k] M) (M ⊗[k] B)), ← map_sub]
  congr 1
  apply centerSplit.injective
  rw [centerSplit_conjugation, map_sub, map_one, splitIdempotent, AlgEquiv.apply_symm_apply]
  simp [Prod.sub_def]

private theorem splitIdempotentImage_balance (a : M) :
    splitIdempotentImage * (a ⊗ₜ[k] (1 : B)) =
      splitIdempotentImage * (1 ⊗ₜ[k] algebraMap M B a) := by
  have hleft : algebraMap (M ⊗[k] M) (M ⊗[k] B) (a ⊗ₜ[k] (1 : M)) =
      a ⊗ₜ[k] (1 : B) := by
    simpa only [map_one] using unitaryExtendedCenterAlgebra_tmul (B := B) a (1 : M)
  rw [splitIdempotentImage, ← hleft,
    ← unitaryExtendedCenterAlgebra_tmul (B := B) (1 : M) a, ← map_mul, ← map_mul]
  congr 1
  apply centerSplit.injective
  rw [map_mul, map_mul, splitIdempotent, AlgEquiv.apply_symm_apply]
  change (1 * (a * 1), 0 * (a * cmConjugation k M 1)) =
    (1 * (1 * a), 0 * (1 * cmConjugation k M a))
  simp

private def splitLift : B →ₗ[M] M ⊗[k] B where
  toFun x := splitIdempotentImage * (1 ⊗ₜ[k] x)
  map_add' x y := by rw [TensorProduct.tmul_add, mul_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
    calc
      splitIdempotentImage * (1 ⊗ₜ[k] ((algebraMap M B a) * x)) =
          (splitIdempotentImage * (1 ⊗ₜ[k] algebraMap M B a)) * (1 ⊗ₜ[k] x) := by
        rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = (a ⊗ₜ[k] (1 : B)) * (splitIdempotentImage * (1 ⊗ₜ[k] x)) := by
        rw [← splitIdempotentImage_balance, splitIdempotentImage_commutes, mul_assoc]

private theorem splitLift_mul (x y : B) :
    splitLift (k := k) (M := M) (x * y) =
      splitLift (k := k) (M := M) x * splitLift (k := k) (M := M) y := by
  change splitIdempotentImage * ((1 : M) ⊗ₜ[k] (x * y)) =
    (splitIdempotentImage * ((1 : M) ⊗ₜ[k] x)) * (splitIdempotentImage * ((1 : M) ⊗ₜ[k] y))
  rw [← mul_assoc, mul_assoc splitIdempotentImage ((1 : M) ⊗ₜ[k] x),
    ← splitIdempotentImage_commutes, ← mul_assoc splitIdempotentImage splitIdempotentImage,
    splitIdempotentImage_mul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem splitProjection_lift (x : B) :
    splitProjection (k := k) (M := M) (splitLift (k := k) (M := M) x) = x := by
  change splitProjection (k := k) (M := M) (splitIdempotentImage * (1 ⊗ₜ[k] x)) = x
  rw [map_mul, splitIdempotentImage, splitProjection_center, splitIdempotent,
    AlgEquiv.apply_symm_apply, map_one]
  change 1 * ((algebraMap M B) 1 * x) = x
  simp

private theorem splitLift_projection (x : M ⊗[k] B) :
    splitLift (k := k) (M := M) (splitProjection x) = splitIdempotentImage * x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
      change splitIdempotentImage * (1 ⊗ₜ[k] ((algebraMap M B a) * x)) =
        splitIdempotentImage * (a ⊗ₜ[k] x)
      rw [← one_mul (1 : M), ← Algebra.TensorProduct.tmul_mul_tmul,
        ← mul_assoc, ← splitIdempotentImage_balance, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

section Coefficients

variable (R : Type) [CommRing R] [Algebra M R]

private def coefficientProjection : R ⊗[M] (M ⊗[k] B) →ₐ[R] R ⊗[M] B :=
  Algebra.TensorProduct.map (AlgHom.id R R) (splitProjection (k := k) (M := M))

private def coefficientLift : R ⊗[M] B →ₗ[R] R ⊗[M] (M ⊗[k] B) :=
  (splitLift (k := k) (M := M)).baseChange R

private def coefficientSplitting (s : SecondKindInvolution k M B) :
    AlgebraInvolution.CentralExchangeSplitting ((s.involution.baseChange M).baseChange R)
      (R ⊗[M] B) where
  idempotent := (1 : R) ⊗ₜ[M] splitIdempotentImage
  idempotent_mul_self := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, splitIdempotentImage_mul]
  idempotent_mul_comm x := by
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          splitIdempotentImage_commutes]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  involution_idempotent := by
    rw [AlgebraInvolution.baseChange_tmul, splitIdempotentImage_conjugation,
      TensorProduct.tmul_sub]
    rfl
  projection := (coefficientProjection (k := k) (B := B) R).toRingHom
  lift := coefficientLift (k := k) (B := B) R
  lift_mul x y := by
    change coefficientLift (k := k) R (x * y) =
      coefficientLift (k := k) R x * coefficientLift (k := k) R y
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [add_mul, map_add, hx, hz]
    | tmul r x =>
        induction y using TensorProduct.inductionOn with
        | add y z hy hz => simp only [mul_add, map_add, hy, hz]
        | tmul t y =>
            simp only [coefficientLift, LinearMap.baseChange_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, splitLift_mul]
  projection_lift x := by
    change coefficientProjection (k := k) R (coefficientLift (k := k) R x) = x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
        simp only [coefficientProjection, coefficientLift, LinearMap.baseChange_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, splitProjection_lift]
    | add x y hx hy => simp only [map_add, hx, hy]
  lift_projection x := by
    change coefficientLift (k := k) R (coefficientProjection (k := k) R x) =
      ((1 : R) ⊗ₜ[M] splitIdempotentImage) * x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
        simp only [coefficientProjection, coefficientLift, LinearMap.baseChange_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, splitLift_projection,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]

omit [NumberField k] [IsTotallyReal k] [NumberField M] [IsTotallyComplex M]
  [IsQuadraticExtension k M] in
private theorem coefficientProjection_naturality
    {R' : Type} [CommRing R'] [Algebra M R'] (a : R →ₐ[M] R')
    (x : R ⊗[M] (M ⊗[k] B)) :
    coefficientProjection (k := k) R' (AlgebraInvolution.changeCoefficients a x) =
      AlgebraInvolution.changeCoefficients a (coefficientProjection (k := k) R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Coefficients

section GroupScheme

open AlgebraInvolution

variable {κ : Type} [Fintype κ] [FiniteDimensional M B]
  (b : Module.Basis κ k B) (s : SecondKindInvolution k M B)

local notation "S" => Spec (CommRingCat.of M)
local notation "G" => SchemeModel.groupScheme (b.baseChange M) (s.involution.baseChange M)
local notation "U" => FiniteAlgebraUnits.groupScheme (Module.finBasis M B)
local notation "Z" => CommGroupScheme.toGrp (Gm S)

private abbrev sectionAlgebra (T : Over S) : CommAlgCat M :=
  ((algΓ (CommRingCat.of M)).obj T).unop

private def splitGroupPoints (T : Over S) :
    (T ⟶ (G).X) ≃* (sectionAlgebra T ⊗[M] B)ˣ × (sectionAlgebra T)ˣ :=
  (SchemeModel.pointsEquiv (b.baseChange M) (s.involution.baseChange M) T).trans
    (coefficientSplitting (sectionAlgebra T) s).similitudesEquiv

private def splitProductPoints (T : Over S) :
    (T ⟶ (U ⊗ Z).X) ≃* (sectionAlgebra T ⊗[M] B)ˣ × (sectionAlgebra T)ˣ :=
  (productPointsEquiv U Z T).trans
    (MulEquiv.prodCongr (FiniteAlgebraUnits.pointsEquiv (Module.finBasis M B) T)
      (Gm.pointsEquiv S T))

private def splitPointRestriction {T T' : Over S} (a : T' ⟶ T) :
    ((sectionAlgebra T ⊗[M] B)ˣ × (sectionAlgebra T)ˣ) →*
      ((sectionAlgebra T' ⊗[M] B)ˣ × (sectionAlgebra T')ˣ) :=
  let f := ((algΓ (CommRingCat.of M)).map a).unop.hom
  (Units.map (changeCoefficients (A := B) f).toMonoidHom).prodMap
    (Units.map f.toMonoidHom)

omit [FiniteDimensional M B] in
private theorem splitGroupPoints_natural {T T' : Over S} (a : T' ⟶ T)
    (x : T ⟶ (G).X) :
    splitGroupPoints b s T' (a ≫ x) = splitPointRestriction a (splitGroupPoints b s T x) := by
  simp only [splitGroupPoints, MulEquiv.trans_apply, SchemeModel.pointsEquiv_naturality]
  apply Prod.ext
  · apply Units.ext
    exact coefficientProjection_naturality (sectionAlgebra T)
      ((algΓ (CommRingCat.of M)).map a).unop.hom _
  · rfl

omit [NumberField M] [IsTotallyComplex M] in
private theorem splitProductPoints_natural {T T' : Over S} (a : T' ⟶ T)
    (x : T ⟶ (U ⊗ Z).X) :
    splitProductPoints (B := B) T' (a ≫ x) =
      splitPointRestriction a (splitProductPoints (B := B) T x) := by
  simp only [splitProductPoints, MulEquiv.trans_apply, productPointsEquiv_naturality]
  apply Prod.ext
  · exact FiniteAlgebraUnits.pointsEquiv_naturality (Module.finBasis M B) a _
  · exact Gm.pointsEquiv_naturality S a _

private def splitSimilitudeIso : G ≅ U ⊗ Z :=
  GroupScheme.isoOfPointModels (fun T => (sectionAlgebra T ⊗[M] B)ˣ × (sectionAlgebra T)ˣ)
    splitPointRestriction (splitGroupPoints b s) splitProductPoints
    (fun a x => splitGroupPoints_natural b s a x) (fun a x => splitProductPoints_natural a x)

/-- A central simple algebra with a second-kind involution has a connected reductive
similitude group over the fixed field of its quadratic center. -/
theorem similitude_isConnectedReductive [Algebra.IsCentral M B] [IsSimpleRing B] :
    IsConnectedReductive (SchemeModel.groupScheme b s.involution) := by
  apply IsConnectedReductive.of_fieldExtension (K := M)
  apply IsConnectedReductive.of_iso (similitudeBaseChangeIso b s.involution)
  apply IsConnectedReductive.of_iso (splitSimilitudeIso b s)
  exact DirectProduct.isConnectedReductive_tensor
    (FiniteAlgebraUnits.isConnectedReductive M B (Module.finBasis M B))
    isSplitTorus_gm.isConnectedReductive

end GroupScheme

end Langlands.BaseChange.Unitary
