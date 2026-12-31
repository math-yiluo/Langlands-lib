import Langlands.Stabilization.Geometric.ParameterSpreading
import Langlands.Global.NumberFieldAlmostAllLocalPoints
import Langlands.AlgebraicGeometry.SchemeLimitAffineProof
import Langlands.Global.AdelicSpreadProductProof
import Langlands.Global.AdelicSpreadEventualSeparationProof

/-! # Local parameters on a smooth geometrically connected affine scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Filter
open scoped ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global.IntegralModelCompletions
open Langlands.AlgebraicGeometry.SchemeLimitModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Global.UniformlyIntegralPoints

private theorem affine_stage
    (R : Type u) [CommRing R] {J : Type u} [SmallCategory J] [IsFiltered J]
    (A : J ⥤ CommAlgCat.{u} R) (c : Cocone A) (hc : IsColimit c)
    (M : Over (Spec (CommRingCat.of R)))
    [QuasiCompact M.hom] [QuasiSeparated M.hom]
    (h : IsAffine (pullback M.hom (spectrumBaseMap R A c))) :
    ∃ j : J, IsAffine (pullback M.hom ((spectrumStructure R A).app (op j))) := by
  let : IsAffine (pullback (spectrumBaseMap R A c) M.hom) :=
    IsAffine.of_isIso (pullbackSymmetry _ _).hom
  obtain ⟨j, hj⟩ := Langlands.AlgebraicGeometry.AffineLimit.exists_isAffine_level
    (spectrumDiagram R A) (spectrumStructure R A) M.hom (spectrumCone R A c)
    (spectrumConeIsLimit R A c hc) (spectrumBaseMap R A c) (spectrumCone_compat R A c)
  exact ⟨j.unop, IsAffine.of_isIso (pullbackSymmetry _ _).hom⟩

variable {F : Type u} [Field F] [NumberField F]

private theorem affine_enlargement (S : Finset (FinitePlace F))
    (M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace F)).integer F))))
    [QuasiCompact M.hom] [IsSeparated M.hom]
    (h : IsAffine (numberFieldModelGenericFiber F S M).left) :
    ∃ U : AdelicLevelIndexAbove S,
      IsAffine (numberFieldLevelModelBaseChange F U.property M).left :=
  affine_stage ((S : Set (FinitePlace F)).integer F)
    (numberFieldSIntegersOverDiagram F S) (numberFieldSIntegersOverCocone F S)
    (numberFieldSIntegersOverIsColimit F S) M h

private theorem affine_model (X : Over (Spec (CommRingCat.of F)))
    [IsAffine X.left] [Smooth X.hom] [GeometricallyConnected X.hom] :
    ∃ (S : Finset (FinitePlace F))
      (M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace F)).integer F)))),
      Algebra.FiniteType ℤ ((S : Set (FinitePlace F)).integer F) ∧ IsAffine M.left ∧
      Smooth M.hom ∧ GeometricallyConnected M.hom ∧
      Nonempty (numberFieldModelGenericFiber F S M ≅ X) := by
  let : IsAffineHom X.hom := isAffineHom_of_isAffine _
  obtain ⟨S, M, _, hsm, hqc, hsep, hconn, ⟨e⟩⟩ := exists_numberFieldSmoothConnectedModel F X
  let : IsAffine ((Over.forget _).obj X) := inferInstanceAs (IsAffine X.left)
  obtain ⟨U, hU⟩ := affine_enlargement S M (IsAffine.of_isIso ((Over.forget _).mapIso e).hom)
  let N := numberFieldLevelModelBaseChange F U.property M
  let : IsAffine N.left := hU
  let : IsAffineHom N.hom := isAffineHom_of_isAffine _
  let : Smooth N.hom := by dsimp [N, numberFieldLevelModelBaseChange]; infer_instance
  let : GeometricallyConnected N.hom := by
    dsimp [N, numberFieldLevelModelBaseChange]; infer_instance
  let V := numberFieldPrincipalLevelAbove F U.val
  let Q := numberFieldLevelModelBaseChange F V.property N
  refine ⟨V.val, Q, numberFieldPrincipalLevelAbove_finiteType F U.val, ?_, ?_, ?_,
    ⟨numberProductGenericFiberCompIso F U.val N V.property ≪≫
      numberProductGenericFiberCompIso F S M U.property ≪≫ e⟩⟩
  · let : IsAffineHom Q.hom := by
      dsimp [Q, numberFieldLevelModelBaseChange]
      infer_instance
    exact isAffine_of_isAffineHom Q.hom
  · dsimp [Q, numberFieldLevelModelBaseChange]
    infer_instance
  · dsimp [Q, numberFieldLevelModelBaseChange]
    infer_instance

local instance localValuation (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

private theorem model_points (S : Finset (FinitePlace F))
    (M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace F)).integer F))))
    [Algebra.FiniteType ℤ ((S : Set (FinitePlace F)).integer F)] [IsAffine M.left]
    [Smooth M.hom] [GeometricallyConnected M.hom] :
    ∃ T : Finset (FinitePlace F), ∀ (v : FinitePlace F) (hv : v ∉ S), v ∉ T →
      letI := (canonicalIntegerMap F S ⟨v, hv⟩).toAlgebra
      Nonempty (RingPoint ((S : Set (FinitePlace F)).integer F) M ↥𝒪[FiniteCompletion F v]) := by
  let R := ↥((S : Set (FinitePlace F)).integer F)
  let : IsAffineHom M.hom := isAffineHom_of_isAffine _
  let B : Over (Spec (CommRingCat.of R)) := Over.mk (𝟙 _)
  let : LocallyOfFiniteType B.hom := by dsimp [B]; infer_instance
  let : CompactSpace B.left := by dsimp [B]; infer_instance
  let f : M ⟶ B := Over.homMk M.hom (by simp [B])
  let lifts := numberFieldComponentAlmostAllIntegralPointLifts
    Langlands.AlgebraicGeometry.uniformLangWeil F R B M f
    (locallyOfFiniteType_toSpecULiftZ_of_over R B) inferInstance
    (inferInstanceAs (Smooth M.hom)) (inferInstanceAs (IsSeparated M.hom))
    (inferInstanceAs (QuasiCompact M.hom)) (inferInstanceAs (GeometricallyConnected M.hom))
  refine ⟨lifts.1, ?_⟩
  intro v hv ht
  let : Algebra R (v.adicCompletionIntegers F) := (integerMap F S ⟨v, hv⟩).toAlgebra
  let : Algebra R ↥𝒪[FiniteCompletion F v] := (canonicalIntegerMap F S ⟨v, hv⟩).toAlgebra
  let p : RingPoint R B (v.adicCompletionIntegers F) :=
    Over.homMk (ringTest R (v.adicCompletionIntegers F)).hom (by simp [B])
  let i : (v.adicCompletionIntegers F) →ₐ[R] ↥𝒪[FiniteCompletion F v] :=
    { (FiniteCompletion.canonicalIntegersEquiv v).symm.toRingHom with
      commutes' := fun _ => rfl }
  exact ⟨RingPoint.changeRing i (lifts.2 v ht p).1⟩

/-- Realize dense local conditions outside finitely many places, preserving
integrality almost everywhere for each regular function. -/
theorem exists_parameters_of_smooth_connected (X : Over (Spec (CommRingCat.of F)))
    [IsAffine X.left] [Smooth X.hom] [GeometricallyConnected X.hom]
    (D : ∀ v : FinitePlace F, RingPoint F X (FiniteCompletion F v) → Prop)
    (hd : ∀ v : FinitePlace F, ∀ W : Set (RingPoint F X (FiniteCompletion F v)),
      IsOpen W → W.Nonempty → ∃ x ∈ W, D v x) :
    ∃ (S : Finset (FinitePlace F))
      (t : ∀ v : FinitePlace F, v ∉ S → RingPoint F X (FiniteCompletion F v)),
      (∀ v hv, D v (t v hv)) ∧
      ∀ a : Γ(X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ hv : v ∉ S,
        affineSchemePointEquiv F X (FiniteCompletion F v) (t v hv) a ∈
          𝒪[FiniteCompletion F v] := by
  classical
  obtain ⟨S, M, hft, ha, hsm, hconn, ⟨e⟩⟩ := affine_model X
  obtain ⟨T, hT⟩ := model_points S M
  have h (v : FinitePlace F) (hv : v ∉ S ∪ T) : ∃ x ∈ parameterSet S e v, D v x := by
    rw [Finset.mem_union, not_or] at hv
    exact hd v _ (isOpen_parameterSet S e v)
      (nonempty_parameterSet S e v hv.1 (hT v hv.1 hv.2))
  refine ⟨S ∪ T, fun v hv => (h v hv).choose, fun v hv => (h v hv).choose_spec.2, ?_⟩
  intro a
  filter_upwards [uniform_parameterSet S e a] with v hv hS
  exact (FiniteCompletion.mem_canonicalIntegers_iff v _).mpr (hv _ (h v hS).choose_spec.1)

end Langlands.Global.UniformlyIntegralPoints
