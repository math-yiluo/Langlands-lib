import Langlands.Global.AdelicLeviFiniteVolume
import Langlands.Global.AdelicSpreadAffineTopologyProof
import Langlands.Global.AdelicSpreadExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof
import Langlands.Global.AdelicTorusOpenImage
import Langlands.Global.SimilitudeNormMultiplierSurjective
import Langlands.Global.SimilitudeSliceWeilFibration
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.GroupScheme.DominantHomFlat
import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Smoothness of the norm-multiplier maps and the adelic openness criterion -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.CartesianMonoidalCategory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Global Langlands.GroupScheme NumberField Topology
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] [CharZero k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- In characteristic zero, a surjective homomorphism of affine finite-type
group schemes is smooth. -/
theorem smooth_of_surjective_affineHom_charZero (f : G ⟶ H)
    [Surjective f.hom.hom.left] : Smooth f.hom.hom.left := by
  have : Smooth H.X.hom := affineCartierSmooth k H inferInstance inferInstance
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k H.X.left H.X.hom
  have : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  have : LocallyOfFiniteType f.hom.hom.left := by
    have : LocallyOfFiniteType (f.hom.hom.left ≫ H.X.hom) := f.hom.hom.w.symm ▸ inferInstance
    exact locallyOfFiniteType_of_comp f.hom.hom.left H.X.hom
  have : Flat f.hom.hom.left := DominantHomFlat.flat_of_isDominant f
  have := Global.AdelicGroupPoints.kernel_isAffine k f
  have := Global.AdelicGroupPoints.kernel_locallyOfFiniteType k f
  have : Smooth (kernel f).X.hom := affineCartierSmooth k (kernel f) inferInstance inferInstance
  have hp : Smooth (fst G.X (kernel f).X).left := by
    change Smooth (pullback.fst G.X.hom (kernel f).X.hom)
    infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (KernelPair.isPullback_scheme f)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp

end Langlands.GroupScheme

namespace Langlands.Global.AdelicGroupPoints

variable {k : Type u} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- Conrad's openness theorem in the regular-function topology on actual
adelic points of affine group schemes over number fields. -/
theorem isOpenMap_of_smooth_surjective_geometricallyConnected (f : G ⟶ H)
    [Smooth f.hom.hom.left] [Surjective f.hom.hom.left]
    [GeometricallyConnected f.hom.hom.left] :
    IsOpenMap (map k G H f) := by
  obtain ⟨S, X, hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence k ∅ G.X
  obtain ⟨T, Y, hY, hYc, ⟨e'⟩⟩ := numberFieldSpreadExistence k ∅ H.X
  let := hX
  let := hXc
  let := hY
  let := hYc
  have hopen := adelicSpreadSmoothOpen.2 k S.val T.val X Y G.X H.X e e' f.hom.hom
  rw [numberFieldSpreadAffineTopology k S.val X G.X e,
    numberFieldSpreadAffineTopology k T.val Y H.X e'] at hopen
  let A := CommAlgCat.of k (Adeles k)
  let eG := G.affinePointsRingPointHomeomorph A
  let eH := H.affinePointsRingPointHomeomorph A
  have hmap : (fun x => eH.symm (eG x ≫ f.hom.hom)) = map k G H f := by
    funext x
    apply eH.injective
    rw [eH.apply_symm_apply]
    simpa only [eG, eH, map_apply, affinePointsTarget_apply] using
      (G.affinePointsRingPointHomeomorph_postcomp A f.hom.hom x).symm
  rw [← hmap]
  exact eH.symm.isOpenMap.comp (hopen.comp eG.isOpenMap)

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Shimura.AlgebraInvolution

open AdelicGroupPoints CentralSimple.UnitaryPoints

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

local notation "D" => σ.rationalNormMultiplierGroupScheme hσ
local notation "G" => SchemeModel.groupScheme b σ
local notation "f" => σ.rationalNormMultiplierHom b hσ

/-- The special unitary scheme over ℚ, given by multiplier and reduced norm one. -/
abbrev rationalSpecialUnitaryGroupScheme : GroupScheme (Spec (CommRingCat.of ℚ)) :=
  GroupScheme.kernel f

/-- The special unitary scheme for a hermitian twist, using the same target torus. -/
abbrev rationalTwistSpecialUnitaryGroupScheme (a : Bˣ) (ha : σ (a : B) = a) :
    GroupScheme (Spec (CommRingCat.of ℚ)) :=
  GroupScheme.kernel (σ.rationalTwistNormMultiplierHom b hσ a ha)

instance rationalNormMultiplierHom_surjective : Surjective (f).hom.hom.left := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierHom_surjective σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) b

instance rationalTwistNormMultiplierHom_surjective (a : Bˣ) (ha : σ (a : B) = a) :
    Surjective (σ.rationalTwistNormMultiplierHom b hσ a ha).hom.hom.left := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierHom_surjective (σ.hermitianTwist a ha)
    (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) b

instance rationalNormMultiplierHom_smooth : Smooth (f).hom.hom.left :=
  smooth_of_surjective_affineHom_charZero f

instance rationalTwistNormMultiplierHom_smooth (a : Bˣ) (ha : σ (a : B) = a) :
    Smooth (σ.rationalTwistNormMultiplierHom b hσ a ha).hom.hom.left :=
  smooth_of_surjective_affineHom_charZero (σ.rationalTwistNormMultiplierHom b hσ a ha)

/-- Geometric connectedness of the kernel gives openness of the adelic
norm-multiplier map. -/
theorem isOpenMap_rationalNormMultiplierHom
    [GeometricallyConnected (σ.rationalSpecialUnitaryGroupScheme b hσ).X.hom] :
    IsOpenMap (AdelicGroupPoints.map ℚ G D f) := by
  let := geometricallyConnected_of_geometricallyConnected_kernel f
  exact isOpenMap_of_smooth_surjective_geometricallyConnected f

/-- Geometric connectedness of the twisted kernel gives the parallel openness assertion. -/
theorem isOpenMap_rationalTwistNormMultiplierHom (a : Bˣ) (ha : σ (a : B) = a)
    [GeometricallyConnected (σ.rationalTwistSpecialUnitaryGroupScheme b hσ a ha).X.hom] :
    IsOpenMap (AdelicGroupPoints.map ℚ (SchemeModel.groupScheme b (σ.hermitianTwist a ha)) D
      (σ.rationalTwistNormMultiplierHom b hσ a ha)) := by
  let f' := σ.rationalTwistNormMultiplierHom b hσ a ha
  let := geometricallyConnected_of_geometricallyConnected_kernel f'
  exact isOpenMap_of_smooth_surjective_geometricallyConnected f'

end Langlands.Shimura.AlgebraInvolution
