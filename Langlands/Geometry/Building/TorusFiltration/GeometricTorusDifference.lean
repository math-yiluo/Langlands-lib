import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadCharacters
import Langlands.Geometry.Building.TorusFiltration.WeilSplitLieComparison
import Langlands.GroupScheme.IntegralModel.SplitTorusBoundedPoints

/-! # The geometric character test for a torus Moy–Prasad representative -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits.IntegralModels Langlands.LocalField Langlands.LocalGalois.Separable
open scoped NNReal TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "Tgeom" => fun T => (CommGroupScheme.baseChange (baseMap K Ω)).obj T

section Relation

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))

/-- Extension of a rational point to the separable closure in the affine
test-algebra convention. -/
def torusGeometricPoint (g : rationalPoints T.toGrp) :
    Lie.AffinePoints (Tgeom T).toGrp Ω :=
  rationalCoeffEquiv Ω _ (rationalExtend K Ω T.toGrp g)

variable [IsAffineHom T.toGrp.X.hom]

private local instance torusGeometricAffine : IsAffineHom ((Tgeom T).toGrp).X.hom := by
  change IsAffineHom (pullback.snd T.toGrp.X.hom (baseMap K Ω))
  infer_instance

/-- Extension of the actual dual-number tangent point to the separable closure. -/
def torusGeometricTangent (X : GenericLie O T.toGrp) :
    Additive (lieKernel (Tgeom T).toGrp Ω) :=
  (Lie.kernelBaseChangeLinearEquiv K Ω T.toGrp Ω).symm
    (lieKernelMapLinear T.toGrp (Algebra.ofId K Ω) (GenericLie.equiv O T.toGrp X))

/-- The difference of the character value from one agrees with its tangent
evaluation modulo depth `s` for all characters over the separable closure. -/
def TorusMoyPrasadCharacterRelation (s : ℝ≥0) (g : rationalPoints T.toGrp)
    (X : GenericLie O T.toGrp) : Prop :=
  ∀ χ : characterLattice (Tgeom T), ((s : ℝ) : WithTop ℝ) ≤ ν
    ((Lie.characterValue χ (torusGeometricPoint F T g) : Ω) - 1 -
      (Lie.characterValue χ (torusGeometricTangent F T X).toMul.val).val.snd)

variable {U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom U.toGrp.X.hom]

omit [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom] in
private theorem torusGeometricPoint_map (f : T ⟶ U) (g : rationalPoints T.toGrp) :
    torusGeometricPoint F U (rationalPoints.map (CommGroupScheme.groupHom f) g) =
      torusGeometricPoint F T g ≫ (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (baseMap K Ω)).map f)).hom.hom := by
  unfold torusGeometricPoint
  rw [rationalExtend_map]
  exact rationalCoeffEquiv_map Ω ((GroupScheme.baseChange (baseMap K Ω)).map
    (CommGroupScheme.groupHom f)) _

private theorem torusGeometricTangent_map (f : T ⟶ U) (X : GenericLie O T.toGrp) :
    torusGeometricTangent F U (GenericLie.map O (CommGroupScheme.groupHom f) X) =
      Lie.targetMapLinear (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (baseMap K Ω)).map f)) Ω
        (torusGeometricTangent F T X) := by
  let q := CommGroupScheme.groupHom f
  let q' := (GroupScheme.baseChange (baseMap K Ω)).map q
  change torusGeometricTangent F U (GenericLie.map O q X) =
    Lie.targetMapLinear q' Ω (torusGeometricTangent F T X)
  apply (Lie.kernelBaseChangeLinearEquiv K Ω U.toGrp Ω).injective
  unfold torusGeometricTangent
  rw [Lie.kernelBaseChangeLinearEquiv_target K Ω Ω q, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  simp only [GenericLie.map_apply, LinearEquiv.apply_symm_apply]
  exact (lieKernelTargetLinear_map q (Algebra.ofId K Ω) (GenericLie.equiv O T.toGrp X)).symm

/-- Homomorphisms of tori preserve the first-order relation by restriction
of characters over the separable closure. -/
theorem TorusMoyPrasadCharacterRelation.map (f : T ⟶ U) {s : ℝ≥0}
    {g : rationalPoints T.toGrp} {X : GenericLie O T.toGrp}
    (h : TorusMoyPrasadCharacterRelation F T s g X) :
    TorusMoyPrasadCharacterRelation F U s (rationalPoints.map (CommGroupScheme.groupHom f) g)
      (GenericLie.map O (CommGroupScheme.groupHom f) X) := by
  intro χ
  rw [torusGeometricPoint_map F T f g, torusGeometricTangent_map F T f X,
    lieKernelTargetLinear_val]
  simpa only [Lie.characterValue_comp] using
    h (((CommGroupScheme.baseChange (baseMap K Ω)).map f) ≫ χ)

end Relation

namespace InducedTorusShallow

open Langlands.BruhatTits.IntegralModels.InducedTorusShallow

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "B" => (∀ i, E i)
local notation "J" => (Σ i, E i →ₐ[K] Ω)

private local instance factorAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance factorModule : ∀ i, Module K (E i) := fun i =>
  @Algebra.toModule _ _ _ _ (factorAlgebra F E i)
private local instance factorSMul : ∀ i, SMul K (E i) :=
  fun i => (factorAlgebra F E i).toSMul
private local instance coefficientAlgebra : Algebra K B := Pi.algebra _ _
private local instance coefficientModule : Module K B := @Algebra.toModule _ _ _ _
  (coefficientAlgebra F E)
private local instance coefficientSMul : SMul K B := (coefficientAlgebra F E).toSMul
private local instance coefficientFinite : Module.Finite K B := Module.Finite.pi
private local instance coefficientProjective : Module.Projective K B :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B)

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) B
local notation "S" => Spec (CommRingCat.of Ω)

private local instance coefficientAffine : IsAffine (W).X.left := by
  change IsAffine (Spec _)
  infer_instance

private def geometricSplitting :
    Tgeom W ≅ splitTorus.commGroupScheme S J :=
  WeilGm.commDecompositionIso (CommRingCat.of K) (CommRingCat.of Ω) B J
    (geometricCoefficientEquiv F E)

private theorem geometricPoint_splitCoordinates (g : rationalPoints (W).toGrp) (j : J) :
    (splitTorus.algebraPointsEquiv J Ω
      (torusGeometricPoint F W g ≫ (CommGroupScheme.groupHom (geometricSplitting F E).hom).hom.hom)
      j : Ω) = j.2 ((WeilGm.rationalUnitsEquiv K B g : B) j.1) := by
  let splitHom := CommGroupScheme.groupHom (geometricSplitting F E).hom
  let y := rationalExtend K Ω (W).toGrp g
  let z := rationalPoints.map splitHom y
  have hz : torusGeometricPoint F W g ≫ splitHom.hom.hom =
      rationalCoeffEquiv Ω (splitTorus S J) z :=
    (rationalCoeffEquiv_map Ω splitHom y).symm
  rw [hz]
  have hco :
      splitTorus.algebraPointsEquiv J Ω (rationalCoeffEquiv Ω (splitTorus S J) z) =
        splitTorus.affinePointsEquiv J (𝟙 S) z := by
    apply (splitTorus.algebraPointsEquiv (R := CommRingCat.of Ω) J Ω).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply (rationalCoeffEquiv Ω (splitTorus S J)).symm.injective
    rw [MulEquiv.symm_apply_apply,
      IntegralModel.SplitTorusClosure.rationalCoeffEquiv_symm_algebraPointsEquiv_symm,
      MulEquiv.symm_apply_apply]
  rw [hco]
  change (splitTorus.affinePointsEquiv J (𝟙 S)
      (rationalPoints.map (CommGroupScheme.groupHom (geometricSplitting F E).hom) y) j : Ω) = _
  rw [geometricSplitting, WeilGm.decomposition_rational_coordinate K Ω B J _ y j]
  dsimp only [y]
  rw [WeilGm.extensionUnitsEquiv_extend]
  change geometricCoefficientEquiv F E (1 ⊗ₜ (WeilGm.rationalUnitsEquiv K B g : B)) j = _
  rw [geometricCoefficientEquiv_tmul, one_mul]

private theorem geometricTangent_splitCoordinates (X : GenericLie O (W).toGrp) :
    (torusGeometricTangent F W X).toMul.val ≫
      (CommGroupScheme.groupHom (geometricSplitting F E).hom).hom.hom =
      (splitTorus.infinitesimalPoint J Ω (geometricCoefficientEquiv F E
        (1 ⊗ₜ depthLieCoordinates F E X))).val := by
  have h := WeilGm.decompositionIso_lie_baseChange K Ω B J
    (geometricCoefficientEquiv F E) (GenericLie.equiv O (W).toGrp X)
  exact congrArg (fun Y : Additive (lieKernel (splitTorus S J) Ω) => Y.toMul.val) h

omit [Fintype I] in
private theorem geometricEmbedding_value (j : J) (z : E j.1) :
    ν (j.2 z) = ν (z : Ω) := by
  let h := MaximalUnramified.valuationSubring_isHenselian F
  rw [MaximalUnramified.coordinateEmbedding_preserves_value F (E j.1) h j.2 z]
  exact (MaximalUnramified.coordinateEmbedding_preserves_value F (E j.1) h (E j.1).val z).symm

/-- The induced Weil comparison satisfies the first-order relation for every
geometric character. -/
theorem minimalCongruentWeilDifference_characterRelation
    (hW : IsInducedTorus W) {r s : ℝ≥0} (hr : 0 < r) (hs : s ≤ 2 * r)
    (g : minimalCongruentPoints F W hW.isTorus r) :
    TorusMoyPrasadCharacterRelation F W s g.val
      (minimalCongruentWeilDifference F E hW r hr g).val := by
  classical
  let X := (minimalCongruentWeilDifference F E hW r hr g).val
  let d := geometricSplitting F E
  let y := torusGeometricPoint F W g.val ≫ (CommGroupScheme.groupHom d.hom).hom.hom
  let v := geometricCoefficientEquiv F E (1 ⊗ₜ depthLieCoordinates F E X)
  have hx : g.val ∈ localGeometricCharacterCongruence F W r := by
    rw [← depthModel_integralPoints_positive F E r hr,
      depthModel_integralPoints_eq_minimalCongruent F E hW hr]
    exact g.property
  have hy (j : J) : ((r : ℝ) : WithTop ℝ) ≤ ν ((splitTorus.algebraPointsEquiv J Ω y j : Ω) - 1) := by
    rw [geometricPoint_splitCoordinates F E, ← map_one j.2, ← map_sub,
      geometricEmbedding_value F E]
    exact (mem_geometricCharacterCongruence_iff F E r hr g.val).mp hx j.1
  have hv (j : J) : v j = (splitTorus.algebraPointsEquiv J Ω y j : Ω) - 1 := by
    change geometricCoefficientEquiv F E (1 ⊗ₜ depthLieCoordinates F E X) j = _
    rw [geometricCoefficientEquiv_tmul, one_mul, minimalCongruentWeilDifference_coordinate,
      geometricPoint_splitCoordinates F E]
    change j.2 (((WeilGm.rationalUnitsEquiv K B g.val : B) j.1) - 1) = _
    rw [map_sub, map_one]
  intro χ
  let χ' := d.inv ≫ χ
  have hc : d.hom ≫ χ' = χ := by simp [χ']
  have hp : Lie.characterValue χ' y = Lie.characterValue χ (torusGeometricPoint F W g.val) := by
    change Lie.characterValue χ' (torusGeometricPoint F W g.val ≫
      (CommGroupScheme.groupHom d.hom).hom.hom) = _
    rw [← Lie.characterValue_comp, hc]
  have ht : Lie.characterValue χ' (splitTorus.infinitesimalPoint J Ω v).val =
      Lie.characterValue χ (torusGeometricTangent F W X).toMul.val := by
    have h := geometricTangent_splitCoordinates F E X
    change (torusGeometricTangent F W X).toMul.val ≫
      (CommGroupScheme.groupHom d.hom).hom.hom = (splitTorus.infinitesimalPoint J Ω v).val at h
    rw [← h, ← Lie.characterValue_comp, hc]
  simpa only [hp, ht] using splitCharacter_difference_depth F hr hs y hy v hv χ'

/-- Coordinate characters detect equality modulo the deeper Lie lattice in
an induced Weil presentation. -/
theorem sub_mem_minimalCongruentLie_of_characterRelation
    (hW : IsInducedTorus W) {s : ℝ≥0} (hs : 0 < s)
    (g : rationalPoints (W).toGrp) (X Y : GenericLie O (W).toGrp)
    (hX : TorusMoyPrasadCharacterRelation F W s g X)
    (hY : TorusMoyPrasadCharacterRelation F W s g Y) :
    X - Y ∈ minimalCongruentLie F W hW.isTorus s := by
  classical
  rw [← depthModel_lieLattice_eq_minimalCongruent F E hW hs, mem_depthModel_lieLattice_iff]
  intro i
  let j : J := ⟨i, (E i).val⟩
  let d := geometricSplitting F E
  let χ := d.hom ≫ splitTorus.proj S J j
  have hε (Z : GenericLie O (W).toGrp) :
      (Lie.characterValue χ (torusGeometricTangent F W Z).toMul.val).val.snd =
        (depthLieCoordinates F E Z i : Ω) := by
    let v := geometricCoefficientEquiv F E (1 ⊗ₜ depthLieCoordinates F E Z)
    change (Lie.characterValue (d.hom ≫ splitTorus.proj S J j)
      (torusGeometricTangent F W Z).toMul.val).val.snd = _
    rw [Lie.characterValue_comp, geometricTangent_splitCoordinates F E]
    change (splitTorus.algebraPointsEquiv J (DualNumber Ω)
      ((splitTorus.algebraPointsEquiv J (DualNumber Ω)).symm
        (fun l => splitTorus.infinitesimalUnit Ω (v l))) j).val.snd = _
    rw [MulEquiv.apply_symm_apply]
    change geometricCoefficientEquiv F E (1 ⊗ₜ depthLieCoordinates F E Z) j = _
    rw [geometricCoefficientEquiv_tmul, one_mul]
    rfl
  let a := (Lie.characterValue χ (torusGeometricPoint F W g) : Ω) - 1
  have hx : ((s : ℝ) : WithTop ℝ) ≤ ν (a - (depthLieCoordinates F E X i : Ω)) := by
    have h := hX χ
    rwa [hε X] at h
  have hy : ((s : ℝ) : WithTop ℝ) ≤ ν (a - (depthLieCoordinates F E Y i : Ω)) := by
    have h := hY χ
    rwa [hε Y] at h
  have h := (le_min hy hx).trans (AddValuation.map_sub ν _ _)
  rw [show (a - (depthLieCoordinates F E Y i : Ω)) - (a - (depthLieCoordinates F E X i : Ω)) =
    (depthLieCoordinates F E X i : Ω) - (depthLieCoordinates F E Y i : Ω) by ring] at h
  rw [map_sub (depthLieCoordinates F E)]
  change ((s : ℝ) : WithTop ℝ) ≤ ν
    ((E i).val (depthLieCoordinates F E X i - depthLieCoordinates F E Y i))
  rw [map_sub]
  exact h

end InducedTorusShallow
end Langlands.Geometry.Building
