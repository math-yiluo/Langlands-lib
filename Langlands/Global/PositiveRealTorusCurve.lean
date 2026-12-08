import Langlands.Global.PositiveRealTorusLog
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.InfiniteAdelicComplexCoefficients
import Langlands.Global.InfinitePlaceMatrixRealization
import Langlands.Global.InfinitePlaceRealizationSmooth
import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.GroupScheme.Torus.RingRepresentationWeights
import Mathlib.LinearAlgebra.Lagrange

/-! # One-parameter curves in the positive real torus -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField Opposite
open scoped BigOperators Classical CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.PositiveRealTorus

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints

section Coordinates

variable {F : Type u} [Field F] [NumberField F]
  {I : Type u} [Fintype I] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  [IsAffine T.toGrp.X.left]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

omit [NumberField F] [IsAffine T.toGrp.X.left] in
private theorem coordinates_affinePointMap
    {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (x : Lie.AffinePoints T.toGrp A) (i : I) :
    coordinates F I T e B (GroupScheme.affinePointMap T.toGrp (CommAlgCat.ofHom f) x) i =
      Units.map f.toRingHom (coordinates F I T e A x i) := by
  rw [← characterValue_coordinateCharacter F I T e B,
    ← characterValue_coordinateCharacter F I T e A]
  unfold Lie.characterValue
  let pre := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op
  let χ := (CommGroupScheme.groupHom (coordinateCharacter F I T e i)).hom.hom
  change Gm.affinePointsEquiv _ ((pre ≫ x) ≫ χ) = _
  rw [Category.assoc]
  exact Gm.affinePointsEquiv_naturality_of_left (CommRingCat.ofHom f.toRingHom) pre rfl (x ≫ χ)

/-- In the infinite factor the positive real torus has the positive unit
coordinates at every infinite place. -/
theorem infinite_full (x : I → ℝ≥0ˣ) :
    infinite F T.toGrp (full F I T e x) =
      (coordinates F I T e (InfiniteAdeleRing F)).symm (fun i => PositiveRealIdeles.infinite F (x i)) := by
  apply (coordinates F I T e (InfiniteAdeleRing F)).injective
  rw [MulEquiv.apply_symm_apply]
  funext i
  change coordinates F I T e _ (GroupScheme.affinePointMap T.toGrp
    (CommAlgCat.ofHom (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) (full F I T e x)) i = _
  rw [coordinates_affinePointMap]
  have hx := congrFun (coordinates_full F I T e x) i
  change coordinates F I T e (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
    (full F I T e x) i = _ at hx
  rw [hx]
  apply Units.ext
  rfl

/-- The finite component of a point in the positive real torus is the identity. -/
theorem finite_full (x : I → ℝ≥0ˣ) : finite F T.toGrp (full F I T e x) = 1 := by
  apply (coordinates F I T e (FiniteAdeleRing (𝓞 F) F)).injective
  rw [map_one]
  funext i
  change coordinates F I T e _ (GroupScheme.affinePointMap T.toGrp
    (CommAlgCat.ofHom (AlgHom.snd F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) (full F I T e x)) i = _
  rw [coordinates_affinePointMap]
  have hx := congrFun (coordinates_full F I T e x) i
  change coordinates F I T e (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
    (full F I T e x) i = _ at hx
  rw [hx]
  apply Units.ext
  rfl

/-- Positive real torus points are the inclusion of their infinite part. -/
theorem ofInfinite_infinite_full (x : I → ℝ≥0ˣ) :
    ofInfinite F T.toGrp (infinite F T.toGrp (full F I T e x)) = full F I T e x := by
  apply (split F T.toGrp).injective
  simp only [split_apply, infinite_ofInfinite, finite_ofInfinite, finite_full]

end Coordinates

private def expUnitHom : Multiplicative ℝ →* ℝ≥0ˣ where
  toFun t := expUnit t.toAdd
  map_one' := by
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_zero
  map_mul' t s := by
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_add t.toAdd s.toAdd

section Exponentials

variable (F : Type u) [Field F] [NumberField F]
  {I : Type u} [Fintype I]

local notation "coords" => RingEquiv.toRingHom (InfiniteAdeleRing.ringEquiv_mixedSpace F)

omit [NumberField F] in
private theorem mixed_infinite_expUnit (r : ℝ) :
    coords (PositiveRealIdeles.infinite F (expUnit r)).val =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) (Real.exp r) := by
  change InfiniteAdeleRing.ringEquiv_mixedSpace F
    (PositiveRealIdeles.infiniteRealEmbedding F (Real.exp r)) = _
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · apply Complex.ofReal_injective
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
    exact PositiveRealIdeles.extensionEmbedding_realEmbedding F w.1 (Real.exp r)
  · exact PositiveRealIdeles.extensionEmbedding_realEmbedding F w.1 (Real.exp r)

omit [NumberField F] in
private theorem mixed_exponentValue_expUnit (v : I → ℝ) (t : ℝ) (m : I → ℤ) :
    coords (splitTorus.exponentValue I (fun i => PositiveRealIdeles.infinite F (expUnit (t * v i)))
        (Multiplicative.ofAdd m)).val =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) (Real.exp (t * ∑ i, (m i : ℝ) * v i)) := by
  classical
  change coords (∏ i, (PositiveRealIdeles.infinite F (expUnit (t * v i))) ^ m i).val = _
  simp only [← map_zpow, ← map_prod, show expUnit = fun r => expUnitHom (Multiplicative.ofAdd r) from rfl]
  have hsum : (∏ i, Multiplicative.ofAdd (t * v i) ^ m i) =
      Multiplicative.ofAdd (t * ∑ i, (m i : ℝ) * v i) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    ring
  rw [hsum]
  exact mixed_infinite_expUnit F _

end Exponentials

set_option maxHeartbeats 600000 in
private theorem exponentialSum_mem_span_nat {V : Type v} [AddCommGroup V] [Module ℝ V]
    {I : Type u} (S : Finset I) (a : I → V) (w : I → ℝ) (t : ℝ) :
    (∑ i ∈ S, Real.exp (t * w i) • a i) ∈ Submodule.span ℝ (Set.range fun n : ℕ =>
      ∑ i ∈ S, Real.exp ((n : ℝ) * w i) • a i) := by
  let r (x : ℝ) := Real.exp (t * Real.log x)
  let nodes := S.image fun i => Real.exp (w i)
  let p : Polynomial ℝ := Lagrange.interpolate nodes id r
  have heval (i : I) (hi : i ∈ S) : p.eval (Real.exp (w i)) = Real.exp (t * w i) := by
    have hmem : Real.exp (w i) ∈ nodes := Finset.mem_image_of_mem _ hi
    have h : p.eval (id (Real.exp (w i))) = r (Real.exp (w i)) :=
      Lagrange.eval_interpolate_at_node r Function.injective_id.injOn hmem
    simpa only [r, id_eq, Real.log_exp] using h
  have hscalar (i : I) (hi : i ∈ S) :
      Real.exp (t * w i) = ∑ n ∈ p.support, p.coeff n * Real.exp ((n : ℝ) * w i) := by
    rw [← heval i hi, Polynomial.eval_eq_sum]
    simp only [Polynomial.sum, Real.exp_nat_mul]
  have hsum : (∑ i ∈ S, Real.exp (t * w i) • a i) =
      ∑ n ∈ p.support, p.coeff n • (∑ i ∈ S, Real.exp ((n : ℝ) * w i) • a i) := by
    calc
      _ = ∑ i ∈ S, ∑ n ∈ p.support, (p.coeff n * Real.exp ((n : ℝ) * w i)) • a i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hscalar i hi, Finset.sum_smul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum, mul_smul]
  rw [hsum]
  exact Submodule.sum_mem _ (fun n _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

section Curves

variable {F : Type u} [Field F] [NumberField F]
  {I : Type u} [Fintype I] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

/-- In the chosen splitting, exponentiate a vector of real logarithms along a line. -/
def expCurve (v : I → ℝ) (t : ℝ) : intrinsicSubgroup F T :=
  ⟨full F I T e (fun i => expUnit (t * v i)),
    (subgroup_eq_intrinsicSubgroup F I T e).le ⟨_, rfl⟩⟩

theorem continuous_expCurve (v : I → ℝ) : Continuous (expCurve T e v) :=
  ((continuousFull F I T e).continuous.comp
    (continuous_pi fun _ => continuous_expUnit.comp (continuous_id.mul continuous_const))).subtype_mk _

@[simp]
theorem expCurve_zero (v : I → ℝ) : expCurve T e v 0 = 1 := by
  apply Subtype.ext
  change full F I T e (fun i => expUnit (0 * v i)) = 1
  rw [show (fun i => expUnit (0 * v i)) = 1 from funext fun i => by
    rw [zero_mul]
    exact map_one expUnitHom, map_one]

theorem expCurve_add (v : I → ℝ) (t s : ℝ) :
    expCurve T e v (t + s) = expCurve T e v t * expCurve T e v s := by
  apply Subtype.ext
  change full F I T e (fun i => expUnit ((t + s) * v i)) =
    full F I T e (fun i => expUnit (t * v i)) * full F I T e (fun i => expUnit (s * v i))
  rw [← map_mul]
  congr 1
  funext i
  rw [add_mul]
  exact map_mul expUnitHom (Multiplicative.ofAdd (t * v i)) (Multiplicative.ofAdd (s * v i))

theorem expCurve_one_log (x : I → ℝ≥0ˣ) :
    (expCurve T e (fun i => Real.log ((x i : ℝ≥0) : ℝ)) 1).val = full F I T e x := by
  simp only [expCurve, one_mul, expUnit_log]

variable [IsAffine T.toGrp.X.left]
  {M : GroupScheme (Spec (CommRingCat.of F))} (τ : T.toGrp ⟶ M)

local notation "A∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "coords" => RingEquiv.toRingHom (InfiniteAdeleRing.ringEquiv_mixedSpace F)

/-- The infinite projection of the positive real curve, pushed into the given group. -/
def archimedeanExpCurve (v : I → ℝ) (t : ℝ) : InfiniteAdelicGroupPoints F M :=
  GroupScheme.affinePointsTarget T.toGrp τ A∞ (infinite F T.toGrp (expCurve T e v t).val)

@[simp]
theorem archimedeanExpCurve_zero (v : I → ℝ) : archimedeanExpCurve T e τ v 0 = 1 := by
  simp only [archimedeanExpCurve, expCurve_zero, Subgroup.coe_one, map_one]

theorem archimedeanExpCurve_add (v : I → ℝ) (t s : ℝ) :
    archimedeanExpCurve T e τ v (t + s) = archimedeanExpCurve T e τ v t * archimedeanExpCurve T e τ v s := by
  simp only [archimedeanExpCurve, expCurve_add, Subgroup.coe_mul, map_mul]

variable [IsAffine M.X.left]

theorem map_expCurve_eq_ofInfinite (v : I → ℝ) (t : ℝ) :
    map F T.toGrp M τ (expCurve T e v t).val =
      ofInfinite F M (archimedeanExpCurve T e τ v t) := by
  rw [archimedeanExpCurve, ← map_ofInfinite]
  exact congrArg (map F T.toGrp M τ) (ofInfinite_infinite_full T e _).symm

open GeneralLinear SplitTorusRepresentationWeights

variable {N : ℕ} (ρ : MatrixRepresentation M (Fin N))

local notation "Mat" => Matrix (Fin N) (Fin N) (mixedEmbedding.mixedSpace F)

private def mixedMatrix : InfiniteAdelicGroupPoints F M →* Mat :=
  (Units.coeHom Mat).comp ((Matrix.GeneralLinearGroup.map coords).comp (ρ.affineMatrix A∞))

omit [NumberField F] in
private theorem mixedMatrix_injective (hρ : IsClosedSubgroup ρ) :
    Function.Injective (mixedMatrix ρ) := by
  let : T2Space (↑A∞) :=
    inferInstanceAs (T2Space ((w : NumberField.InfinitePlace F) → w.Completion))
  intro a b hab
  apply (ρ.isClosedEmbedding_affineMatrix A∞ hρ).injective
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
  exact congrArg (fun A : Mat => A i j) hab

omit [IsAffine M.X.left] in
private theorem mixedMatrix_archimedeanExpCurve (v : I → ℝ) (t : ℝ) :
    mixedMatrix ρ (archimedeanExpCurve T e τ v t) =
      ∑ m ∈ weightSupport ρ I (e.inv ≫ τ),
        Real.exp (t * ∑ i, (m i : ℝ) * v i) •
          (fun a b => coords (algebraMap F (InfiniteAdeleRing F)
            (weight ρ I (e.inv ≫ τ) m a b)) : Mat) := by
  let x (i : I) := PositiveRealIdeles.infinite F (expUnit (t * v i))
  have hPoint : archimedeanExpCurve T e τ v t =
      (splitTorus.algebraPointsEquiv I (InfiniteAdeleRing F)).symm x ≫ (e.inv ≫ τ).hom.hom := by
    change (infinite F T.toGrp (full F I T e (fun i => expUnit (t * v i)))) ≫ τ.hom.hom = _
    rw [infinite_full, coordinates_symm_apply, Category.assoc]
    rfl
  apply Matrix.ext
  intro a b
  change coords ((affinePointsEquiv (Fin N) (CommRingCat.of F) A∞
    (archimedeanExpCurve T e τ v t ≫ ρ.hom.hom) : Matrix (Fin N) (Fin N) (InfiniteAdeleRing F)) a b) = _
  rw [hPoint, Category.assoc, affinePointsEquiv_eval ρ I (e.inv ≫ τ) (A := InfiniteAdeleRing F) x]
  simp only [map_sum, Finset.sum_apply, Algebra.smul_def, map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mixed_exponentValue_expUnit F v t m, mul_comm]
  rfl

end Curves

open GeneralLinear SplitTorusRepresentationWeights

/-- Every archimedean positive-real curve is smooth. If its time-one point is
central in the target group, the entire curve is central. -/
def PositiveRealTorusCentralCurveStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (I : Type u) [Fintype I]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.toGrp.X.left]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left]
    (τ : T.toGrp ⟶ M) (d : ℕ) (hM : SmoothOfRelativeDimension d M.X.hom),
    IsConnectedReductive M →
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F M hM
    ∀ v : I → ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ (archimedeanExpCurve T e τ v) ∧
      ((∀ a, Commute (archimedeanExpCurve T e τ v 1) a) →
        ∀ t a, Commute (archimedeanExpCurve T e τ v t) a)

set_option maxHeartbeats 1000000 in
theorem positiveRealTorusCentralCurve : PositiveRealTorusCentralCurveStatement.{u} := by
  intro F _ _ I _ T _ e M _ τ d hM hMr
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hM
  dsimp only
  intro v
  obtain ⟨N, ρ, hρ, _⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization M hMr
  let Ainf := CommAlgCat.of F (InfiniteAdeleRing F)
  let κ := RingEquiv.toRingHom (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  let EMat := Matrix (Fin N) (Fin N) (mixedEmbedding.mixedSpace F)
  let : CompleteSpace EMat :=
    inferInstanceAs (CompleteSpace (Fin N → Fin N → mixedEmbedding.mixedSpace F))
  let curve := archimedeanExpCurve T e τ v
  let P := mixedMatrix ρ
  let S := weightSupport ρ I (e.inv ≫ τ)
  let a (m : I → ℤ) : EMat :=
    fun i j => κ (algebraMap F (InfiniteAdeleRing F) (weight ρ I (e.inv ≫ τ) m i j))
  let w (m : I → ℤ) := ∑ i, (m i : ℝ) * v i
  have hMatrix (t : ℝ) : P (curve t) = ∑ m ∈ S, Real.exp (t * w m) • a m :=
    mixedMatrix_archimedeanExpCurve T e τ ρ v t
  constructor
  · apply (contMDiff_iff_coordinateSmooth F M 𝓘(ℝ, ℝ) hM curve).mpr
    apply MatrixRepresentation.coordinateSmooth_of_postcomp ρ hρ Ainf κ 𝓘(ℝ, ℝ)
    apply (coordinateSmooth_iff_contMDiff (Fin N) (CommRingCat.of F) Ainf κ 𝓘(ℝ, ℝ) _).mpr
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EMat) ∞ (fun t => P (curve t))
    rw [funext hMatrix]
    apply ContDiff.contMDiff
    apply ContDiff.sum
    intro m _
    exact (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).smul contDiff_const
  · intro hCent t b
    have hPow (n : ℕ) : curve (n : ℝ) = curve 1 ^ n := by
      induction n with
      | zero => simp only [curve, Nat.cast_zero, archimedeanExpCurve_zero, pow_zero]
      | succ n ih =>
        rw [Nat.cast_succ, show curve ((n : ℝ) + 1) = curve (n : ℝ) * curve 1 from
          archimedeanExpCurve_add T e τ v _ _, ih, pow_succ]
    let L : EMat →ₗ[ℝ] EMat := LinearMap.mulRight ℝ (P b) - LinearMap.mulLeft ℝ (P b)
    have hSpan : P (curve t) ∈ Submodule.span ℝ (Set.range fun n : ℕ => P (curve (n : ℝ))) := by
      simp only [hMatrix]
      exact exponentialSum_mem_span_nat S a w t
    have hKer : Submodule.span ℝ (Set.range fun n : ℕ => P (curve (n : ℝ))) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      have h := (((hCent b).pow_left n).map P).eq
      rw [← hPow] at h
      exact sub_eq_zero.mpr h
    change curve t * b = b * curve t
    apply mixedMatrix_injective ρ hρ
    rw [map_mul, map_mul]
    exact sub_eq_zero.mp (hKer hSpan)

end Langlands.Global.PositiveRealTorus
