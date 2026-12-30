import Langlands.GroupScheme.IntegralModel.GeometricLattice
import Langlands.GroupScheme.IntegralModel.GeometricReduction
import Langlands.GroupScheme.IntegralModel.SpectralIntegralPointAction
import Langlands.GroupScheme.IntegralModel.GenericCoordinateDenominator
import Langlands.GroupScheme.Rational.ValuedBoundedProducts
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # Bounding inertia-fixed generic points in a smooth model -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Matrix Pointwise

universe u

namespace Langlands.GroupScheme.IntegralModel.GeometricReduction

open GaloisPointComparison GaloisPoint
open Langlands.LocalGalois Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private theorem integral_bounded {L : Type u} [Field L] [ValuativeRel L]
    {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffine H.X.left]
    (R : ValuationSubring L) (hr : R = (valuation L).valuationSubring)
    (M : IntegralModel R L H) :
    IsAlgebraicallyBounded L H.X (M.integralPoints : Set (rationalPoints H)) := by
  subst R
  intro a
  obtain ⟨s, hs, he⟩ := M.exists_mul_evaluation_mem_range a
  have hs' : algebraMap (valuation L).valuationSubring L s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
  refine ⟨(algebraMap (valuation L).valuationSubring L s)⁻¹, inv_ne_zero hs', fun g hg => ?_⟩
  obtain ⟨r, hr⟩ := he g hg
  have h : rationalPointAlgebraHom L H.X g a =
      H.affinePointEvaluation (CommAlgCat.of L L) (rationalCoeffEquiv L H g) a := by
    rw [rationalCoeffEquiv_eq]
    exact affineSchemePointEquiv_apply_eq_evaluation H _ a
  rw [h, (valuation L).vle_iff_le, map_inv₀, ← one_div,
    le_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hs')), mul_comm, ← map_mul, ← hr]
  exact r.property

private theorem coefficient_matrix {F L : Type u} [Field F] [Field L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (g : rationalPoints (baseChanged F L G)) :
    (ρ.baseChange (baseMap F L)).rationalMatrix g =
      ρ.affineMatrix (CommAlgCat.of F L) (baseChangeCoeffEquiv F L G g) := by
  rw [RealCompactForm.rationalMatrix_eq_coeffMatrix, baseChangeCoeffEquiv_eq_affineBaseChange,
    rationalCoeffEquiv_eq]
  let e := affinePointsBaseChangeMulEquiv F L L G
  let y := rationalPointEquiv L (baseChanged F L G).X g
  have h := ρ.baseChange_affineMatrix_affinePointsBaseChangeMulEquiv (e.symm y)
  change (ρ.baseChange (Spec.algebraMap F L)).affineMatrix _ (e (e.symm y)) = _ at h
  rw [e.apply_symm_apply] at h
  exact h

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F
local notation "E" => inertiaFixedField F
local notation "H" => baseChanged F E G
local notation "J" => baseChanged F K G
local notation "e" => baseChangeCoeffEquiv F E G
local notation "e'" => baseChangeCoeffEquiv F K G

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F
local instance : ValuativeRel (inertiaFixedField F) :=
  ValuativeRel.ofValuation (fixedFieldValued F).v
local instance : ValuativeRel (SeparableClosure F) :=
  ValuativeRel.ofValuation (sepClosureValuation F)

private theorem inertia_descend [IsAffine G.X.left] (x : Lie.AffinePoints G K)
    (hx : ∀ σ ∈ separableInertia F, conjugate F K G σ x = x) :
    ∃ g : rationalPoints H, relativeExtend F E K G (e g) = x := by
  let f := coordinates F G K x
  have hf (a) : f a ∈ (inertiaFixedField F).toSubalgebra := by
    apply (mem_inertiaFixedField_iff F _).mpr
    intro σ hσ
    exact (coordinates_conjugate F K G σ x a).symm.trans
      (congrArg (fun y => coordinates F G K y a) (hx σ hσ))
  let g := (coordinates F G E).symm (f.codRestrict (inertiaFixedField F).toSubalgebra hf)
  refine ⟨(e).symm g, ?_⟩
  rw [MulEquiv.apply_symm_apply]
  apply (coordinates F G K).injective
  ext a
  rw [coordinates_relativeExtend]
  unfold g
  rw [Equiv.apply_symm_apply]
  rfl

private theorem entries_bound {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    [IsAffine (J).X.left]
    (S : Set (rationalPoints J)) (hs : IsAlgebraicallyBounded K (J).X S)
    (B : Subgroup (rationalPoints H))
    (hb : ∀ g ∈ B, (e').symm (relativeExtend F E K G (e g)) ∈ S) :
    (ρ.baseChange (baseMap F E)).HasBoundedRationalEntries (B : Set (rationalPoints H)) := by
  intro i j
  obtain ⟨c, -, hc⟩ := (ρ.baseChange (baseMap F K)).hasBoundedRationalEntries_of_isAlgebraicallyBounded
    S hs i j
  obtain ⟨b, hb'⟩ := NormedField.exists_lt_norm F (sepClosureValuation F c)
  have hnb : b ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hb'
    exact (not_lt_of_ge (by positivity)) hb'
  refine ⟨algebraMap F E b, (map_ne_zero _).mpr hnb, fun g hg => ?_⟩
  have h := hc _ (hb g hg)
  rw [coefficient_matrix, MulEquiv.apply_symm_apply] at h
  rw [coefficient_matrix]
  have hm : ρ.affineMatrix (CommAlgCat.of F K) (relativeExtend F E K G (e g)) =
      Matrix.GeneralLinearGroup.map (algebraMap E K)
        (ρ.affineMatrix (CommAlgCat.of F E) (e g)) :=
    ρ.affineMatrix_naturality (CommAlgCat.ofHom (IsScalarTower.toAlgHom F E K)) (e g)
  rw [hm] at h
  change fixedFieldValuation F _ ≤ fixedFieldValuation F (algebraMap F E b)
  rw [fixedFieldValuation_base]
  exact le_trans h (show sepClosureValuation F c ≤ ‖b‖₊ from hb'.le)

local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := valuation F) (vA := fixedFieldValuation F)
local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := valuation F) (vA := fixedFieldValuation F)
local instance : Algebra ↥𝒪[F] (sepClosureIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := valuation F) (vA := sepClosureValuation F)
local instance : IsScalarTower ↥𝒪[F] (sepClosureIntegers F) (SeparableClosure F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := valuation F) (vA := sepClosureValuation F)

private theorem integral_extend (M : IntegralModel 𝒪[F] F G) (g : rationalPoints H)
    (hg : g ∈ M.baseChangeUnramified.integralPoints) :
    (e').symm (relativeExtend F E K G (e g)) ∈ (M.baseChangeSpectral K).integralPoints := by
  have he := M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates
    (fixedFieldIntegers F) E (e g)
  rw [mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply] at he
  have hk := M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates
    (sepClosureIntegers F) K (relativeExtend F E K G (e g))
  rw [mem_coefficientIntegralPoints_iff] at hk
  apply hk.mpr
  intro a
  obtain ⟨y, hy⟩ := he.mp hg a
  refine ⟨fixedFieldIntegerInclusion F y, ?_⟩
  unfold relativeExtend
  rw [G.affinePointEvaluation_map]
  exact congrArg (algebraMap E K) hy

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- Put the shifted generic sections inside a single smooth ground model.
Both integral images are compared after extension to the separable closure. -/
theorem exists_containing_model {A : Type u} [Group A]
    (M : IntegralModel (sepClosureIntegers F) K J)
    (a : Lie.AffinePoints G K) (f : A →* Lie.AffinePoints G K)
    (hf : ∀ x, ∃ y ∈ M.integralPoints, f x = a⁻¹ * e' y * a)
    (hi : ∀ σ ∈ separableInertia F, ∀ x, conjugate F K G σ (f x) = f x)
    (hs : ∀ σ : Gal(K/F), ∀ x, ∃ y, f y = conjugate F K G σ (f x)) :
    ∃ N : IntegralModel 𝒪[F] F G, N.IsSmooth ∧
      ∀ x, (e').symm (f x) ∈ (N.baseChangeSpectral K).integralPoints := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : IsAffineHom (J).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let _ : LocallyOfFiniteType (J).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let _ : IsAffine (J).X.left := isAffine_of_isAffineHom (J).X.hom
  let c := (e').symm a⁻¹
  have hr : sepClosureIntegers F = (valuation K).valuationSubring := by
    let _ : Valuation.Compatible (sepClosureValuation F) := Valuation.Compatible.ofValuation _
    exact (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv (sepClosureValuation F) (valuation K))
  have hb := isAlgebraicallyBounded_conj_of_finiteType (integral_bounded _ hr M) c
  let B := f.range.comap ((relativeExtend F E K G).comp (e).toMonoidHom)
  have hB (σ : Gal(E/F)) (g : rationalPoints H) (hg : g ∈ B) :
      rationalConjugate F E G σ g ∈ B := by
    obtain ⟨x, hx⟩ := hg
    change f x = relativeExtend F E K G (e g) at hx
    obtain ⟨y, hy⟩ := hs (σ.liftNormal K) x
    refine ⟨y, ?_⟩
    change f y = relativeExtend F E K G (e (rationalConjugate F E G σ g))
    rw [hy, hx, baseChangeCoeffEquiv_rationalConjugate, relativeExtend_conjugate_lift]
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  obtain ⟨N, hn, hN⟩ := exists_smooth_model ρ hρ B hB (entries_bound ρ _ hb B (by
    intro g hg
    obtain ⟨x, hx⟩ := hg
    change f x = relativeExtend F E K G (e g) at hx
    obtain ⟨y, hy, he⟩ := hf x
    rw [← hx, he, map_mul, map_mul, MulEquiv.symm_apply_apply]
    have hca : (e').symm a = c⁻¹ := by simp [c]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton c) hy) hca))
  refine ⟨N, hn, fun x => ?_⟩
  obtain ⟨g, hg⟩ := inertia_descend (f x) (fun σ hσ => hi σ hσ x)
  rw [← hg]
  exact integral_extend N g (hN ⟨x, hg.symm⟩)

end Langlands.GroupScheme.IntegralModel.GeometricReduction
