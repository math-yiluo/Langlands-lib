import Langlands.Endoscopy.Rigid.KottwitzEvaluation
import Langlands.Endoscopy.Rigid.KottwitzDescent
import Langlands.Endoscopy.Rigid.KottwitzFinite
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingReduction
import Langlands.GaloisCohomology.Field.RelativeInflation

/-! # The finite tensor calculation in geometric points -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.KottwitzSplit

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GaloisPoint ClassFieldTheory.Local GaloisCohomology LocalDuality Tate groupCohomology
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (F L K : Type u) [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
    [Algebra L K] [IsScalarTower F L K] (S : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "A" => unitsRepresentation F L
local notation "D" => latticeRepresentation F L S
local notation "V" => (A ⊗ D : Rep (ULift ℤ) Gal(L/F))
local notation "B" => affinePoints S.toGrp (CommAlgCat.of F K)
local notation "extY" => cocharacterLattice.towerExtension F L K S

open StarActionFiniteStage in
private theorem tower_eq (ν : Ylat F L S) :
    Geometry.Building.Kottwitz.extendGeometricCocharacters F L K S ν =
      cocharacterLattice.towerExtension F L K S ν := by
  let b := algebraBaseMap F L
  let j := algebraBaseMap L K
  let c := algebraBaseMap F K
  let i := towerIsoOf b j S c Lie.algebraBaseMap_tower
  apply Additive.toMul.injective
  change _ = CommGroupScheme.groupHom (cocharacterLattice.baseChange j (baseChanged F L S) ν) ≫
    CommGroupScheme.groupHom i.inv
  unfold i
  rw [cocharacterLattice.groupHom_towerIsoOf_inv]
  rfl

/-- Evaluate a finite tensor and extend the resulting point. -/
def eval (x : V) : B :=
  relativeExtend F L K S.toGrp (coefficientEvaluation F L S x).toMul

theorem eval_add (x y : V) : eval F L K S (x + y) = eval F L K S x * eval F L K S y := by
  unfold eval
  rw [map_add, toMul_add, _root_.map_mul]

theorem eval_zero : eval F L K S 0 = 1 := by
  unfold eval
  rw [map_zero, toMul_zero, map_one]

theorem eval_sub (x y : V) : eval F L K S (x - y) = eval F L K S x / eval F L K S y := by
  rw [eq_div_iff_mul_eq', ← eval_add, sub_add_cancel]

theorem eval_pure (x : A) (y : Ylat F L S) :
    eval F L K S (x ⊗ₜ[IntegralScalar.{u}] y) =
      cocharacterEvalHom (extY y) (unitInclusion L K x).toMul := by
  rw [← tower_eq]
  exact Geometry.Building.Kottwitz.relativeExtend_coefficientEvaluation_tmul F L K S x y

variable [IsGalois F L] (hs : IsSplitTorus (baseChanged F L S).toGrp)

local notation "p" => (AlgEquiv.restrictNormalHom L : Gal(K/F) →* Gal(L/F))

include hs in
theorem ext_act (σ : Gal(K/F)) (y : Ylat F L S) :
    extY ((D).ρ (p σ) y) = torusAction F K S σ (extY y) :=
  cocharacterLattice.towerExtension_galois F L K S hs (σ.restrictNormal L) σ
    (fun x => (σ.restrictNormal_commutes L x).symm) y

variable (hS : IsTorus S.toGrp)

include hs hS in
theorem eval_act (σ : Gal(K/F)) (x : V) :
    eval F L K S ((V).ρ (p σ) x) = σ • eval F L K S x := by
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  have h : (coefficientEvaluation F L S ((V).ρ (p σ) x)).toMul =
      conjugate F L S.toGrp (p σ) (coefficientEvaluation F L S x).toMul :=
    congrArg (fun a : Additive (affinePoints S.toGrp (CommAlgCat.of F L)) => a.toMul)
      (Rep.hom_comm_apply (tensorPointIso F L S hs).hom (p σ) x)
  exact (congrArg (relativeExtend F L K S.toGrp) h).trans
    (relativeExtend_conjugate F L K S.toGrp σ _)

include hS hs in
omit [IsGalois F L] in
theorem eval_injective : Function.Injective (eval F L K S) := by
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  exact fun _ _ h => (coefficientPointEquiv F L S hs).injective
    (Additive.toMul.injective (relativeExtend_injective F L K S.toGrp h))

variable [IsGalois F K] [IsGalois L K]

include hS hs in
omit [IsGalois F K] in
theorem eval_fixed (b : B) (hb : ∀ σ, p σ = 1 → σ • b = b) :
    ∃ x, eval F L K S x = b := by
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  let x : relativeFixedSubgroup F L K S.toGrp :=
    ⟨b, fun τ => hb (τ.restrictScalars F) (restrictNormal_relativeAut F L K τ)⟩
  obtain ⟨a, ha⟩ := (coefficientPointEquiv F L S hs).surjective
    (Additive.ofMul (relativeAlgebraicDescend F L K S.toGrp x))
  refine ⟨a, ?_⟩
  rw [coefficientPointEquiv_apply] at ha
  unfold eval
  rw [ha, toMul_ofMul]
  exact relativeExtend_relativeAlgebraicDescend F L K S.toGrp x

variable [Fintype Gal(L/F)] (a : cocycles₂ (unitsRepresentation F L))

/-- The cochain evaluated at geometric points, indexed by the finite group. -/
def standard (y : Ylat F L S) (g : Gal(L/F)) : B :=
  eval F L K S (normZeroCochain A D a y g)

omit [IsGalois F L] [IsGalois F K] [IsGalois L K] in
theorem standard_sub (y z : Ylat F L S) (g : Gal(L/F)) :
    standard F L K S a (y - z) g = standard F L K S a y g / standard F L K S a z g := by
  unfold standard
  rw [KottwitzFinite.cochain_sub, eval_sub]

omit [IsGalois F L] [IsGalois F K] [IsGalois L K] in
theorem standard_one (h0 : a (1,1) = 0) (y : Ylat F L S) :
    standard F L K S a y 1 = 1 := by
  simp only [standard, normZeroCochain, cocycles₂_map_one_fst, h0, TensorProduct.zero_tmul,
    Finset.sum_const_zero, eval_zero]

include hs hS in
omit [IsGalois F K] [IsGalois L K] in
theorem differential (y : Ylat F L S) (σ τ : Gal(K/F)) :
    standard F L K S a y (p σ) * σ • standard F L K S a y (p τ) =
      standard F L K S a y (p (σ * τ)) *
        cocharacterEvalHom (extY ((D).ρ.norm y)) (unitInclusion L K (a (p σ, p τ))).toMul := by
  have h := KottwitzFinite.differential A D a y (p σ) (p τ)
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at h
  unfold standard
  rw [_root_.map_mul, mul_comm, ← eval_act F L K S hs hS, ← eval_add, h, eval_add, eval_pure, mul_comm]

include hS hs in
theorem section_surj (ha : IsTateClass A (H2π _ a)) (h0 : a (1,1) = 0)
    (m : (D).ρ.invariants) (c : Gal(K/F) → B) (hlc : IsLocallyConstant c)
    (hc : ∀ σ τ, c σ * σ • c τ = c (σ * τ) *
      cocharacterEvalHom (extY m.val) (unitInclusion L K (a (p σ, p τ))).toMul) :
    ∃ (y : Ylat F L S) (b : B), (D).ρ.norm y = m.val ∧
      ∀ σ, c σ = b⁻¹ * standard F L K S a y (p σ) * σ • b := by
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F L S hs
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L S hs
  let k (g h : Gal(L/F)) : V := a (g,h) ⊗ₜ[IntegralScalar.{u}] m.val
  have hk (g) : k g 1 = 0 := by
    simp only [k, cocycles₂_map_one_snd, h0, map_zero, TensorProduct.zero_tmul]
  have hk' (g) : k 1 g = 0 := by
    simp only [k, cocycles₂_map_one_fst, h0, TensorProduct.zero_tmul]
  have hm (σ τ : Gal(K/F)) : c σ * σ • c τ = c (σ * τ) * eval F L K S (k (p σ) (p τ)) := by
    unfold k
    rw [eval_pure, hc]
  have hres := KottwitzDescent.restriction F L K S.toGrp hs c hlc (by
    intro σ τ hσ
    change p σ = 1 at hσ
    rw [hm, hσ, hk', eval_zero, mul_one])
  obtain ⟨z,b,hz,hb⟩ := KottwitzDescent.descend p V (eval F L K S)
    (eval_add F L K S) (eval_act F L K S hs hS) (eval_injective F L K S hs hS)
    (AlgEquiv.restrictNormalHom_surjective K) (eval_fixed F L K S hs hS)
    c k hk hk' hm hres
  obtain ⟨y,v,hy,hv⟩ := KottwitzFinite.section_surj A D a ha m z hz
  refine ⟨y, b * eval F L K S v, hy, fun σ => ?_⟩
  have hv' := sub_eq_iff_eq_add.mp (hv (p σ))
  rw [hb, hv', eval_add, eval_sub, eval_act F L K S hs hS, smul_mul', mul_inv, div_eq_mul_inv]
  unfold standard
  have aux {G : Type u} [CommGroup G] (x y z w t : G) :
      x * (y * z * w) * t = x * z * w * (t * y) := by ac_rfl
  exact aux _ _ _ _ _

include hS hs in
theorem principal_iff (ha : IsTateClass A (H2π _ a)) (y : Ylat F L S) :
    ((D).ρ.norm y = 0 ∧ ∃ b : B, ∀ σ, standard F L K S a y (p σ) = b⁻¹ * σ • b) ↔
      Representation.Coinvariants.mk (integralAction D) y = 0 := by
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F L S hs
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L S hs
  rw [← KottwitzFinite.principal_iff A D a ha]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,hb⟩
    exact KottwitzDescent.principal p V (eval F L K S)
      (eval_add F L K S) (eval_act F L K S hs hS) (eval_injective F L K S hs hS)
      (AlgEquiv.restrictNormalHom_surjective K) (eval_fixed F L K S hs hS)
      (normZeroCochain A D a y) b hb
  · rintro ⟨v,hv⟩
    refine ⟨eval F L K S v, fun σ => ?_⟩
    unfold standard
    rw [← hv, eval_sub, eval_act F L K S hs hS, div_eq_mul_inv, mul_comm]

end Langlands.Endoscopy.Rigid.KottwitzSplit
