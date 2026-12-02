import Langlands.Geometry.Building.TameDescent.WeilRestrictionSplitTorus
import Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Rational.GenericLieWeights
import Langlands.GroupScheme.Torus.RootSupportBaseChange

/-! # Lie weights under Weil evaluation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "Hl" => baseChanged k l H
local notation "ev" => weilEvaluation k l G
local notation "Rk" => CommRingCat.of k
local notation "Rl" => CommRingCat.of l

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

local instance : IsAffineHom (weilRestriction k l G).X.hom :=
  isAffineHom_of_isAffine (weilRestriction k l G).X.hom

local instance : IsAffineHom (baseChanged k l (weilRestriction k l G)).X.hom := by
  change IsAffineHom (pullback.snd (weilRestriction k l G).X.hom (baseMap k l))
  infer_instance

open Lie

section DualPoints

attribute [local instance] AffineWeil.coefficientBaseAlgebra AffineWeil.coefficientScalarTower

private def dualPointsEquiv : Lie.AffinePoints H (DualNumber k) ≃*
    Lie.AffinePoints G (DualNumber l) :=
  (AffineWeil.pointsEquiv k l G (DualNumber k)).trans
    (G.affinePointFunctor.mapIso
      (CommAlgCat.isoMk (tensorEquiv k l))).groupIsoToMulEquiv

private theorem basePointsEquiv_reduction (x : Lie.AffinePoints H (DualNumber k)) :
    AffineWeil.basePointsEquiv k l G (reduction H x) =
      reduction G (dualPointsEquiv k l G x) := by
  let r := TrivSqZeroExt.fstHom k k k
  let s := TrivSqZeroExt.fstHom l l l
  let e := (Algebra.TensorProduct.rid k l l).toAlgHom
  have h : e.comp (Algebra.TensorProduct.lTensor (S := l) l r) =
      s.comp (tensorTo k l) := by
    apply Algebra.TensorProduct.ext
    · ext
    · apply DualNumber.algHom_ext
      change e (1 ⊗ₜ[k] r DualNumber.eps) =
        (tensorTo k l (Algebra.TensorProduct.includeRight (DualNumber.eps : DualNumber k))).fst
      rw [show r DualNumber.eps = 0 from rfl, TensorProduct.tmul_zero, map_zero,
        tensorTo_includeRight, GeneralLinear.DualNumber.coefficientMap_eps]
      rfl
  change G.affinePointMap (CommAlgCat.ofHom e)
      (AffineWeil.pointsEquiv k l G k ((H).affinePointMap (CommAlgCat.ofHom r) x)) =
    G.affinePointMap (CommAlgCat.ofHom s)
      (G.affinePointMap (CommAlgCat.ofHom (tensorTo k l))
        (AffineWeil.pointsEquiv k l G (DualNumber k) x))
  rw [AffineWeil.pointsEquiv_naturality, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← GroupScheme.affinePointMap_comp, ← GroupScheme.affinePointMap_comp]
  exact congrArg (fun f => G.affinePointMap (CommAlgCat.ofHom f)
    (AffineWeil.pointsEquiv k l G (DualNumber k) x)) h

private theorem dualPointsEquiv_kernelFieldExtension (x : lieKernel H k) :
    (targetMap ev l (kernelFieldExtension (K := l) H x)).val =
      dualPointsEquiv k l G x.val := by
  let a := GeneralLinear.DualNumber.coefficientAlgMap (R := Rk) (Algebra.ofId k l)
  let p := (H).affinePointMap (CommAlgCat.ofHom a) x.val
  have hpt : (affineBaseChangeEquiv k l H (DualNumber l)).symm p =
      affinePointsBaseChangeMulEquiv k l (DualNumber l) H p := by
    apply (affineBaseChangeEquiv k l H (DualNumber l)).injective
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [affineBaseChangeEquiv_left]
    have h := congrArg (fun z => z.left)
      ((affinePointsBaseChangeMulEquiv k l (DualNumber l) H).symm_apply_apply p)
    rw [affinePointsBaseChangeMulEquiv_symm_left] at h
    exact h.symm
  have ha : (AlgHom.liftEquiv k l (DualNumber k) (DualNumber l)) a = tensorTo k l := by
    apply Algebra.TensorProduct.ext
    · ext
    · apply DualNumber.algHom_ext
      change ((AlgHom.liftEquiv k l (DualNumber k) (DualNumber l)) a)
          (1 ⊗ₜ[k] DualNumber.eps) =
        tensorTo k l (Algebra.TensorProduct.includeRight (DualNumber.eps : DualNumber k))
      simp [a, Algebra.smul_def, GeneralLinear.DualNumber.coefficientMap_eps]
      exact GeneralLinear.DualNumber.coefficientMap_eps (Algebra.ofId k l).toRingHom
  change (affineBaseChangeEquiv k l H (DualNumber l)).symm p ≫ (ev).hom.hom = _
  rw [hpt]
  refine (weilEvaluation_affinePointMap_of_tower k l G (DualNumber l) (DualNumber k)
    a x.val).trans ?_
  rw [ha]
  rfl

/-- Extension of a ground-field tangent followed by Weil evaluation is a
bijection of the actual tangent groups over their respective fields. -/
theorem weilLieEvaluation_bijective :
    Function.Bijective (fun x : lieKernel H k =>
      targetMap ev l (kernelFieldExtension (K := l) H x)) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply (dualPointsEquiv k l G).injective
    exact (dualPointsEquiv_kernelFieldExtension k l G x).symm.trans
      ((congrArg Subtype.val h).trans (dualPointsEquiv_kernelFieldExtension k l G y))
  · intro y
    obtain ⟨x, hx⟩ := (dualPointsEquiv k l G).surjective y.val
    have hx₀ : reduction H x = 1 := by
      apply (AffineWeil.basePointsEquiv k l G).injective
      have h := (basePointsEquiv_reduction k l G x).trans (congrArg (reduction G) hx)
      have h₁ : reduction G y.val = 1 := y.property
      exact h.trans (h₁.trans (map_one (AffineWeil.basePointsEquiv k l G)).symm)
    exact ⟨⟨x, hx₀⟩, Subtype.ext ((dualPointsEquiv_kernelFieldExtension k l G ⟨x, hx₀⟩).trans hx)⟩

end DualPoints

private abbrev weilLieMap : Additive (lieKernel Hl Rl) →ₗ[Rl] Additive (lieKernel G Rl) :=
  targetMapLinear (R := Rl) ev Rl

private theorem weilLieEvaluation_bijective_linear :
    Function.Bijective (fun x : Additive (lieKernel H k) =>
      weilLieMap k l G (schemeScalarExtension (K := l) H (1 ⊗ₜ[k] x))) := by
  simp only [schemeScalarExtension_one_tmul]
  change Function.Bijective ((Additive.ofMul ∘
    (fun x : lieKernel H k => targetMap ev l (kernelFieldExtension (K := l) H x))) ∘
      Additive.ofMul.symm)
  exact
    ((Additive.ofMul.bijective.comp (weilLieEvaluation_bijective k l G)).comp
      Additive.ofMul.symm.bijective)

/-- A linear map carrying each summand of a spanning family into the corresponding summand
of an internal direct sum, and surjective, maps a zero summand to a zero summand. -/
private theorem eq_bot_of_surjective_of_mapsTo_component {K V W J : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [DecidableEq J]
    (p : J → Submodule K V) (q : J → Submodule K W) (hp : iSup p = ⊤)
    (hq : DirectSum.IsInternal q) (f : V →ₗ[K] W) (hf : Function.Surjective f)
    (hpq : ∀ c x, x ∈ p c → f x ∈ q c) (j : J) (hj : p j = ⊥) : q j = ⊥ := by
  let π := weightComponentProjection q hq j
  have hk : (⊤ : Submodule K V) ≤ LinearMap.ker (π.comp f) := by
    rw [← hp]
    refine iSup_le fun c => ?_
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    rcases eq_or_ne c j with rfl | hc
    · rw [hj, Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
    · exact weightComponentProjection_of_mem_ne q hq j (hpq c x hx) hc
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  have h := hk (Submodule.mem_top (x := x))
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at h
  rw [Submodule.mem_bot]
  exact (weightComponentProjection_of_mem q hq j hy).symm.trans h

set_option maxHeartbeats 800000 in
private theorem weilLieEvaluation_mem_weightSpace {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ weilRestriction k l G)
    (c : characterLattice ((CommGroupScheme.baseChange (baseMap k l)).obj S))
    (x : Additive (lieKernel Hl Rl))
    (hx : x ∈ weightSpace (T := (CommGroupScheme.baseChange b).obj S)
      ((GroupScheme.baseChange b).map i) c) :
    weilLieMap k l G x ∈ weightSpace (T := (CommGroupScheme.baseChange b).obj S)
      ((GroupScheme.baseChange b).map i ≫ ev) c :=
  lieKernelHomLinear_mem_weightSpace (R := Rl) (G := G)
    (T := (CommGroupScheme.baseChange b).obj S) ev ((GroupScheme.baseChange b).map i) c hx

private theorem weilLieEvaluation_surjective :
    Function.Surjective (weilLieMap k l G) := by
  intro y
  obtain ⟨x, hx⟩ := (weilLieEvaluation_bijective_linear k l G).surjective y
  exact ⟨_, hx⟩

set_option maxHeartbeats 800000 in
private theorem weilEvaluation_weightSpace_eq_bot {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ weilRestriction k l G) (hS : IsSplitTorus S.toGrp)
    (a : characterLattice S) (ha : weightSpace i a = ⊥) :
    weightSpace (weilEvaluatedTorus k l G i) (characterLattice.baseChange (baseMap k l) S a) =
      ⊥ := by
  classical
  have hp := isInternal_weightSpace_of_isSplitTorus l Hl
    ((CommGroupScheme.baseChange (baseMap k l)).obj S) (hS.baseChange (baseMap k l))
    ((GroupScheme.baseChange (baseMap k l)).map i)
  have hq := isInternal_weightSpace_of_isSplitTorus l G
    ((CommGroupScheme.baseChange (baseMap k l)).obj S) (hS.baseChange (baseMap k l))
    (weilEvaluatedTorus k l G i)
  exact eq_bot_of_surjective_of_mapsTo_component _ _ hp.submodule_iSup_eq_top hq
    (weilLieMap k l G) (weilLieEvaluation_surjective k l G)
    (weilLieEvaluation_mem_weightSpace k l G i) _
    ((weightSpace_baseChange_eq_bot_iff (K := l) H S hS i a).mpr ha)

set_option maxHeartbeats 800000 in
private theorem weightSpace_eq_bot_of_weilEvaluation {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ weilRestriction k l G) (a : characterLattice S)
    (ha : weightSpace (weilEvaluatedTorus k l G i)
      (characterLattice.baseChange (baseMap k l) S a) = ⊥) :
    weightSpace i a = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := weilLieEvaluation_mem_weightSpace k l G i _ _
    (weightSpace_baseChange_mem (K := l) H i a hx)
  change weilLieMap k l G (schemeScalarExtension (K := l) H (1 ⊗ₜ[k] x)) ∈
    weightSpace (weilEvaluatedTorus k l G i) (characterLattice.baseChange (baseMap k l) S a) at h
  rw [ha, Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  apply (weilLieEvaluation_bijective_linear k l G).injective
  change weilLieMap k l G (schemeScalarExtension (K := l) H (1 ⊗ₜ[k] x)) =
    weilLieMap k l G (schemeScalarExtension (K := l) H (1 ⊗ₜ[k] 0))
  rw [h, TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]

set_option maxHeartbeats 800000 in
/-- The torus character correspondence preserves and reflects actual relative roots. -/
theorem mem_relativeRoots_weilEvaluatedTorus_iff {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ weilRestriction k l G) (hS : IsSplitTorus S.toGrp)
    (a : characterLattice S) :
    characterLattice.baseChange (baseMap k l) S a ∈ relativeRoots (weilEvaluatedTorus k l G i) ↔
      a ∈ relativeRoots i := by
  have hneq : characterLattice.baseChange (baseMap k l) S a ≠ 0 ↔ a ≠ 0 :=
    not_congr ((characterLattice.baseChangeEquiv (baseMap k l) S hS).map_eq_zero_iff)
  rw [mem_relativeRoots, mem_relativeRoots, hneq]
  exact and_congr_right fun _ => not_congr
    ⟨weightSpace_eq_bot_of_weilEvaluation k l G i a, weilEvaluation_weightSpace_eq_bot k l G i hS a⟩

end Langlands.Geometry.Building
