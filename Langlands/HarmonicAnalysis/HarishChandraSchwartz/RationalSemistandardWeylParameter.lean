import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylCoordinates
import Langlands.Representation.Plancherel.ActualParabolicUnitaryTranslation
import Langlands.Representation.Plancherel.RationalUnitaryCharacterIso

/-! # Actual unitary parameters for the two Levi presentations -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency.types true

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylComparison

open DynamicOppositeStandardIntertwining (parameterScheme parameterHomeomorph
  parameterTransport normCharacters)
open ActualParabolicUnitaryTranslation
open ActualConjugateLeviV3 WeylOrbits

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {p q : SemistandardSpectralIndex i}
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hχ : Dynamic.centralizer χ = p.levi) (m : LeviModel p)

local instance modelAffine {s : SemistandardSpectralIndex i} (l : LeviModel s) :
    IsAffine l.scheme.X.left :=
  have := l.reductive.isAffineHom
  isAffine_of_isAffineHom l.scheme.X.hom

local instance modelTopology {s : SemistandardSpectralIndex i} (l : LeviModel s) :
    TopologicalSpace (rationalPoints l.scheme) := rationalPointTopology F l.scheme.X

include hχ in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
private theorem parameterRepresents : p.levi.IsRepresentedBy (Dynamic.Affine.centralizerHom χ) :=
  hχ ▸ Dynamic.Affine.isRepresentedBy_centralizerHom χ

private def dynamicModelIso : parameterScheme χ ≅ m.scheme :=
  (parameterRepresents χ hχ).isoOfIsRepresentedBy m.represents

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
private theorem dynamicModelIso_inv_comp :
    (dynamicModelIso χ hχ m).inv ≫ Dynamic.Affine.centralizerHom χ = m.inclusion := by
  have h : (dynamicModelIso χ hχ m).hom ≫ m.inclusion = Dynamic.Affine.centralizerHom χ :=
    (parameterRepresents χ hχ).isoOfIsRepresentedBy_hom_comp m.represents
  rw [← h, Iso.inv_hom_id_assoc]

/-- The identity on ambient points from the intrinsic Levi to the dynamic Levi. -/
abbrev dynamicLeviPullback : levi p ≃ₜ* DynamicOppositeStandardIntertwining.levi χ :=
  conjugationEquiv (1 : rationalPoints G) (CoefficientFiber.leviMembership χ hχ)

private theorem dynamicLeviPullback_coe (x : levi p) :
    (dynamicLeviPullback χ hχ x : rationalPoints G) = (x : rationalPoints G) := by
  simp only [dynamicLeviPullback, conjugationEquiv_apply, inv_one, one_mul, mul_one]

/-- Transport between the actual unramified unitary characters of the
representing centralizer and those of the intrinsic Levi. -/
def dynamicCharacterEquiv :
    unitaryUnramifiedCharacters (normCharacters χ) ≃ₜ*
      unitaryUnramifiedCharacters m.normCharacters :=
  (rationalUnitaryCharacterIso (dynamicModelIso χ hχ m)).trans
    (unitaryUnramifiedCharactersHomeomorph m.pointHomeomorph
      (fun ψ => (rationalNormCharacters m.scheme ψ).toMul))

private theorem map_dynamicModelIso_inv (x : levi p) :
    rationalPoints.map (dynamicModelIso χ hχ m).inv (m.pointHomeomorph.symm x) =
      (parameterHomeomorph χ).symm (dynamicLeviPullback χ hχ x) := by
  apply (parameterHomeomorph χ).injective
  rw [(parameterHomeomorph χ).apply_symm_apply]
  apply Subtype.ext
  calc
    _ = (m.pointHomeomorph.symm x ≫ (dynamicModelIso χ hχ m).inv.hom.hom) ≫
          (Dynamic.Affine.centralizerHom χ).hom.hom :=
        parameterHomeomorph_apply_coe χ _
    _ = (m.pointHomeomorph (m.pointHomeomorph.symm x) : rationalPoints G) := by
      rw [LeviModel.pointHomeomorph_coe, rationalPoints.map_apply, Category.assoc]
      rw [← Grp.comp_hom_hom, dynamicModelIso_inv_comp]
    _ = (x : rationalPoints G) :=
      congrArg Subtype.val (m.pointHomeomorph.apply_symm_apply x)
    _ = _ := (dynamicLeviPullback_coe χ hχ x).symm

/-- Evaluation in the two presentations uses the same literal Levi point. -/
theorem dynamicCharacterEquiv_apply
    (z : unitaryUnramifiedCharacters (normCharacters χ)) (x : levi p) :
    (dynamicCharacterEquiv χ hχ m z).val x =
      (parameterTransport χ (ActualCommonLeviV3.unitaryParameter χ z)).val
        (dynamicLeviPullback χ hχ x) := by
  change z.val (rationalPoints.map (dynamicModelIso χ hχ m).inv (m.pointHomeomorph.symm x)) =
    z.val ((parameterHomeomorph χ).symm (dynamicLeviPullback χ hχ x))
  exact congrArg z.val (map_dynamicModelIso_inv χ hχ m x)

/-- The canonical intrinsic torus coordinates, used on the dynamic parameters. -/
abbrev dynamicUnitaryCoordinates :
    unitaryUnramifiedCharacters (normCharacters χ) ≃ₜ* (Fin (rationalImageRank m.scheme) → Circle) :=
  (dynamicCharacterEquiv χ hχ m).trans m.unitaryCoordinates

/-- Every dynamic parameter point has Laurent evaluation in these coordinates. -/
theorem dynamicUnitaryCoordinates_hasLaurent :
    HasLaurentUnitaryCoordinates (normCharacters χ)
      (dynamicUnitaryCoordinates χ hχ m).toMulEquiv := by
  intro y
  let e := dynamicCharacterEquiv χ hχ m
  let x := (dynamicLeviPullback χ hχ).symm (parameterHomeomorph χ y)
  obtain ⟨k, hk⟩ := m.unitaryCoordinates_hasLaurent x
  refine ⟨k, fun z => ?_⟩
  let v := m.unitaryCoordinates.symm z
  have hx : (parameterHomeomorph χ).symm (dynamicLeviPullback χ hχ x) = y :=
    (congrArg (parameterHomeomorph χ).symm
      ((dynamicLeviPullback χ hχ).apply_symm_apply (parameterHomeomorph χ y))).trans
      ((parameterHomeomorph χ).symm_apply_apply y)
  have he : (e (e.symm v)).val x = (e.symm v).val y :=
    (dynamicCharacterEquiv_apply χ hχ m (e.symm v) x).trans
      (congrArg (e.symm v).val hx)
  change ((e.symm v).val y : ℂ) = _
  exact (congrArg (fun a : ℂˣ => (a : ℂ))
    (he.symm.trans (congrArg (fun w => w.val x) (e.apply_symm_apply v)))).trans (hk z)

variable (m' : LeviModel q) (hP : torusCentralizer i ≤ p.levi)
  (K : OpenSubgroup (rationalPoints G)) (n : CompactLift (p := p) (q := q) hP K)

set_option hygiene false in
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "hχg" => conjugateAnchor_eq hP K n χ hχ
set_option hygiene false in
local notation "C" => conjugateCharacterEquiv hP K n m m'

private theorem dynamicLeviPullback_conjugation (x : levi q) :
    (leviConjugation χ g).symm (dynamicLeviPullback χg hχg x) =
      dynamicLeviPullback χ hχ (leviPullback hP K n x) := by
  apply (leviConjugation χ g).injective
  rw [(leviConjugation χ g).apply_symm_apply]
  apply Subtype.ext
  calc
    _ = (x : rationalPoints G) := dynamicLeviPullback_coe χg hχg x
    _ = g * (g⁻¹ * (x : rationalPoints G) * g) * g⁻¹ := by
      simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
    _ = _ := by
      rw [leviConjugation_apply_coe, dynamicLeviPullback_coe]
      rfl

/-- Dynamic unitary conjugation agrees with the intrinsic Weyl pullback. -/
theorem dynamicCharacterEquiv_conjugate
    (z : unitaryUnramifiedCharacters (normCharacters χ)) :
    dynamicCharacterEquiv χg hχg m' (unitaryConjugateParameter χ g z) =
      C (dynamicCharacterEquiv χ hχ m z) := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  calc
    _ = (parameterTransport χg (ActualCommonLeviV3.unitaryParameter χg
          (unitaryConjugateParameter χ g z))).val (dynamicLeviPullback χg hχg x) :=
        dynamicCharacterEquiv_apply χg hχg m' _ x
    _ = (parameterTransport χ (ActualCommonLeviV3.unitaryParameter χ z)).val
          ((leviConjugation χ g).symm (dynamicLeviPullback χg hχg x)) :=
        unitaryParameter_conjugation_apply χ g z _
    _ = (parameterTransport χ (ActualCommonLeviV3.unitaryParameter χ z)).val
          (dynamicLeviPullback χ hχ (leviPullback hP K n x)) :=
        congrArg _ (dynamicLeviPullback_conjugation χ hχ hP K n x)
    _ = (dynamicCharacterEquiv χ hχ m z).val (leviPullback hP K n x) :=
        (dynamicCharacterEquiv_apply χ hχ m z _).symm
    _ = _ := (conjugateCharacterEquiv_eval m m' hP K n _ x).symm

/-- The dynamic source point corresponding to a given intrinsic target coordinate. -/
abbrev dynamicSourceParameter (z : Fin (rationalImageRank m'.scheme) → Circle) :
    unitaryUnramifiedCharacters (normCharacters χ) :=
  (dynamicCharacterEquiv χ hχ m).symm ((C).symm (m'.unitaryCoordinates.symm z))

omit [LocallyOfFiniteType G.X.hom] in
/-- The dynamic source point reads as the intrinsic character at the
corresponding source coordinate. -/
theorem dynamicSourceParameter_character (z : Fin (rationalImageRank m'.scheme) → Circle) :
    dynamicCharacterEquiv χ hχ m (dynamicSourceParameter χ hχ m m' hP K n z) =
      m.unitaryCoordinates.symm ((conjugateUnitaryCoordinates m m' hP K n).symm z) :=
  ((dynamicCharacterEquiv χ hχ m).apply_symm_apply _).trans
    (m.unitaryCoordinates.symm_apply_apply _).symm

/-- Character evaluation on the literal source Levi determines the dynamic
parameter at the corresponding source coordinate. -/
theorem eq_dynamicSourceParameter (z : Fin (rationalImageRank m'.scheme) → Circle)
    (w : unitaryUnramifiedCharacters (normCharacters χ))
    (hw : ∀ x : levi p,
      (parameterTransport χ (ActualCommonLeviV3.unitaryParameter χ w)).val
          (dynamicLeviPullback χ hχ x) =
        (m.unitaryCoordinates.symm ((conjugateUnitaryCoordinates m m' hP K n).symm z)).val x) :
    w = dynamicSourceParameter χ hχ m m' hP K n z := by
  apply (dynamicCharacterEquiv χ hχ m).injective
  refine Subtype.ext (ContinuousMonoidHom.ext fun x => ?_)
  exact (dynamicCharacterEquiv_apply χ hχ m w x).trans ((hw x).trans
    (congrArg (fun a => a.val x) (dynamicSourceParameter_character χ hχ m m' hP K n z)).symm)

/-- The dynamic source point conjugates to the very same target coordinate. -/
theorem dynamicSourceParameter_conjugate (z : Fin (rationalImageRank m'.scheme) → Circle) :
    unitaryConjugateParameter χ g (dynamicSourceParameter χ hχ m m' hP K n z) =
      (dynamicUnitaryCoordinates χg hχg m').symm z := by
  apply (dynamicCharacterEquiv χg hχg m').injective
  rw [dynamicCharacterEquiv_conjugate χ hχ m m' hP K n]
  simp only [dynamicSourceParameter, ContinuousMulEquiv.apply_symm_apply]
  exact ((dynamicCharacterEquiv χg hχg m').apply_symm_apply
    (m'.unitaryCoordinates.symm z)).symm

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylComparison
