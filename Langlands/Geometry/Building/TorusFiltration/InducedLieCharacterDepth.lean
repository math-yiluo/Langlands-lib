import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadNaturality
import Langlands.GroupScheme.Torus.ZeroDifferential
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # Tangent character values on the Lie filtration of an induced torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalField
open Langlands.BruhatTits.IntegralModels
open scoped NNReal TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

/-- Integer multiples do not lower a lower bound for an additive valuation. -/
private theorem le_addValuation_intCast_mul {R : Type u} [CommRing R]
    (v : AddValuation R (WithTop ℝ)) {g : WithTop ℝ} {x : R} (hx : g ≤ v x) (n : ℤ) :
    g ≤ v ((n : R) * x) := by
  rw [← zsmul_eq_mul]
  induction n using Int.induction_on with
  | zero =>
    rw [zero_zsmul, AddValuation.map_zero]
    exact le_top
  | succ n ih =>
    rw [add_zsmul, one_zsmul]
    exact AddValuation.map_le_add v ih hx
  | pred n ih =>
    rw [sub_zsmul, one_zsmul]
    exact AddValuation.map_le_add v ih (by rwa [AddValuation.map_neg])

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "Tgeom" => fun T => (CommGroupScheme.baseChange (baseMap K Ω)).obj T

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

/-- The splitting of the multiplicative Weil restriction over the separable closure. -/
private def splitting : Tgeom W ≅ splitTorus.commGroupScheme S J :=
  WeilGm.commDecompositionIso (CommRingCat.of K) (CommRingCat.of Ω) B J
    (geometricCoefficientEquiv F E)

private theorem tangent_splitCoordinates (X : GenericLie O (W).toGrp) :
    (torusGeometricTangent F W X).toMul.val ≫
      (CommGroupScheme.groupHom (splitting F E).hom).hom.hom =
      (splitTorus.infinitesimalPoint J Ω (geometricCoefficientEquiv F E
        (1 ⊗ₜ depthLieCoordinates F E X))).val := by
  have h := WeilGm.decompositionIso_lie_baseChange K Ω B J
    (geometricCoefficientEquiv F E) (GenericLie.equiv O (W).toGrp X)
  exact congrArg (fun Y : Additive (lieKernel (splitTorus S J) Ω) => Y.toMul.val) h

omit [Fintype I] in
private theorem embedding_value (j : J) (z : E j.1) :
    ν (j.2 z) = ν (z : Ω) := by
  let h := MaximalUnramified.valuationSubring_isHenselian F
  rw [MaximalUnramified.coordinateEmbedding_preserves_value F (E j.1) h j.2 z]
  exact (MaximalUnramified.coordinateEmbedding_preserves_value F (E j.1) h (E j.1).val z).symm

/-- On the depth-`s` Lie lattice of an induced Weil restriction, every
geometric character has tangent value of depth at least `s`. -/
theorem tangentCharacter_depth_of_mem (hW : IsInducedTorus W) {s : ℝ≥0} (hs : 0 < s)
    {Y : GenericLie O (W).toGrp} (hY : Y ∈ minimalCongruentLie F W hW.isTorus s)
    (χ : characterLattice (Tgeom W)) :
    ((s : ℝ) : WithTop ℝ) ≤
      ν (Lie.characterValue χ (torusGeometricTangent F W Y).toMul.val).val.snd := by
  classical
  rw [← depthModel_lieLattice_eq_minimalCongruent F E hW hs, mem_depthModel_lieLattice_iff] at hY
  let d := splitting F E
  let χ' := d.inv ≫ χ
  have hc : d.hom ≫ χ' = χ := by simp [χ']
  let v := geometricCoefficientEquiv F E (1 ⊗ₜ depthLieCoordinates F E Y)
  have ht : Lie.characterValue χ (torusGeometricTangent F W Y).toMul.val =
      Lie.characterValue χ' (splitTorus.infinitesimalPoint J Ω v).val := by
    rw [← hc, Lie.characterValue_comp, tangent_splitCoordinates F E]
  rw [ht, splitTorus.characterValue_infinitesimalPoint]
  change ((s : ℝ) : WithTop ℝ) ≤
    ν (∑ j, ((splitTorus.characterLatticeEquiv Ω J χ' j : ℤ) : Ω) * v j)
  apply AddValuation.map_le_sum
  intro j _
  apply le_addValuation_intCast_mul
  change _ ≤ ν (geometricCoefficientEquiv F E (1 ⊗ₜ depthLieCoordinates F E Y) j)
  rw [geometricCoefficientEquiv_tmul, one_mul, embedding_value F E]
  exact hY j.1

/-- The tangent depth bound on an induced Weil restriction, as the character
relation at the identity point. -/
theorem characterRelation_one_of_mem (hW : IsInducedTorus W) {s : ℝ≥0} (hs : 0 < s)
    {Y : GenericLie O (W).toGrp} (hY : Y ∈ minimalCongruentLie F W hW.isTorus s) :
    TorusMoyPrasadCharacterRelation F W s 1 Y := by
  intro χ
  have h1 : torusGeometricPoint F W 1 = 1 := by
    unfold torusGeometricPoint
    rw [map_one, map_one]
  rw [h1, CocharacterDatum.characterValue_one, Units.val_one, sub_self, zero_sub,
    AddValuation.map_neg]
  exact tangentCharacter_depth_of_mem F E hW hs hY χ

end InducedTorusShallow

variable (U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine U.X.left]

omit [IsAffine U.X.left] in
private theorem isInducedTorus_of_iso (h : IsInducedTorus U)
    {V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} (e : U ≅ V) :
    IsInducedTorus V :=
  IsInducedTorus.of_iso (U := U)
    { hom := CommGroupScheme.groupHom e.inv
      inv := CommGroupScheme.groupHom e.hom
      hom_inv_id := congrArg CommGroupScheme.groupHom e.inv_hom_id
      inv_hom_id := congrArg CommGroupScheme.groupHom e.hom_inv_id } h

/-- On an induced torus, a tangent vector of the depth-`s` Lie lattice
(`0 < s`) satisfies the first-order character relation at depth `s` with the
identity point: every geometric character has tangent value of depth at least
`s`. -/
theorem torusMoyPrasadCharacterRelation_one_of_mem (hU : IsInducedTorus U) {s : ℝ≥0}
    (hs : 0 < s) {Y : GenericLie O U.toGrp} (hY : Y ∈ minimalCongruentLie F U hU.isTorus s) :
    TorusMoyPrasadCharacterRelation F U s 1 Y := by
  let p : InducedWeilPresentation F U := Classical.choice (nonemptyInducedWeilPresentation F U hU)
  have hW := isInducedTorus_of_iso F U hU p.iso
  let f := CommGroupScheme.groupHom p.iso.hom
  let g := CommGroupScheme.groupHom p.iso.inv
  have hYW : GenericLie.map O f Y ∈ minimalCongruentLie F _ hW.isTorus s :=
    map_minimalCongruentLie_le F U hU.isTorus hW.isTorus p.iso.hom s
      (Submodule.mem_map_of_mem hY)
  have h := (InducedTorusShallow.characterRelation_one_of_mem F p.E hW hs hYW).map F _ p.iso.inv
  have hfg : f ≫ g = 𝟙 U.toGrp := congrArg CommGroupScheme.groupHom p.iso.hom_inv_id
  change TorusMoyPrasadCharacterRelation F U s (rationalPoints.map g 1)
    (GenericLie.map O g (GenericLie.map O f Y)) at h
  rwa [map_one, ← GenericLie.map_comp, hfg, GenericLie.map_id] at h

/-- On an induced torus, a tangent vector of the depth-`s` Lie lattice
(`0 < s`) has tangent value of depth at least `s` under every geometric
character. -/
theorem tangentCharacter_depth_of_mem_minimalCongruentLie (hU : IsInducedTorus U) {s : ℝ≥0}
    (hs : 0 < s) {Y : GenericLie O U.toGrp} (hY : Y ∈ minimalCongruentLie F U hU.isTorus s)
    (χ : characterLattice (Tgeom U)) :
    ((s : ℝ) : WithTop ℝ) ≤
      ν (Lie.characterValue χ (torusGeometricTangent F U Y).toMul.val).val.snd := by
  have h := torusMoyPrasadCharacterRelation_one_of_mem F U hU hs hY χ
  have h1 : torusGeometricPoint F U 1 = 1 := by
    unfold torusGeometricPoint
    rw [map_one, map_one]
  rwa [h1, CocharacterDatum.characterValue_one, Units.val_one, sub_self, zero_sub,
    AddValuation.map_neg] at h

/-- On an induced torus over the maximal unramified extension of a nonarchimedean
local field, every tangent vector of the depth-`s` Lie lattice (`0 < s`) satisfies
the first-order character relation at depth `s` with the identity point: every
geometric character has tangent value of depth at least `s`. -/
def InducedLieCharacterDepthStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine U.X.left]
    (hU : IsInducedTorus U) {s : ℝ≥0}, 0 < s →
    ∀ {Y : GenericLie (fixedFieldIntegers F) U.toGrp},
      Y ∈ minimalCongruentLie F U hU.isTorus s → TorusMoyPrasadCharacterRelation F U s 1 Y

theorem inducedLieCharacterDepth : InducedLieCharacterDepthStatement.{u} :=
  fun F _ _ _ _ U _ hU _ hs _ hY => torusMoyPrasadCharacterRelation_one_of_mem F U hU hs hY

end Langlands.Geometry.Building
