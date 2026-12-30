import Langlands.Endoscopy.Weighted.FacetRadicalTest
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.FacetTransportProof
import Langlands.Endoscopy.Weighted.RadicalOpposition
import Langlands.Endoscopy.Weighted.LeviBracketProof
import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # A regular element of a chart acts injectively on a dynamic radical -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo Langlands.Endoscopy.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- A rational vector that is regular in a chart for all of its roots has a maximal
torus as its scheme centralizer. -/
theorem Chart.exists_maximalTorus_of_regularIn {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (C : Chart R P) {x : RationalLie.Space C.G}
    (hx : C.RegularIn R x) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ C.G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer C.G x.toMul).IsRepresentedBy j := by
  obtain ⟨X, g, hX, hg⟩ := hx
  obtain ⟨ξ, hξ, hexp⟩ := C.toral X
  have hw := weyl_isUnit_of_good A C.L hp hr
  have hu : IsUnit (C.L.coordinates X
      (rootDiscriminant K C.p.toSplitPinning.rootDatum).val) := by
    let := Fintype.ofFinite C.p.toSplitPinning.rootIndex
    change IsUnit (C.L.coordinates X (∏ i, toralLinear K (C.p.toSplitPinning.rootDatum.root i)))
    rw [map_prod]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [← C.L.root, LeviCoordinates.coordinates_apply]
    exact hX (C.L.index i)
  have hT : IsTorus C.p.torus.toGrp := C.p.isTorus_torus
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have hf := GeometricLie.full_of_pinning C.p (GeometricLie.weylUnitCentralizer _ _) hw ξ _ hξ hu
  have he : adjoint C.G K (C.g⁻¹ * g) (GeometricLie.extend K C.G x).val =
      Lie.targetMapLinear C.p.inclusion K
        (Lie.kernelBaseChangeLinearEquiv F K C.p.torus.toGrp K (Additive.ofMul ξ)) := by
    rw [map_mul, Module.End.mul_apply, hg, hexp, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply, ← Lie.kernelBaseChangeLinearEquiv_target F K K]
    rfl
  rw [← he] at hf
  exact (GeometricLie.toralConjugation C.G C.p.torus C.p.inclusion x (C.g⁻¹ * g)
    C.p.isMaximalTorus hf).1

open LeviLatticeActual in
/-- A vector of the Lie algebra of the centralizer of a cocharacter whose scheme centralizer
is a maximal torus acts injectively on the Lie algebra of the dynamic unipotent subgroup. -/
theorem radical_injective_of_maximalTorus {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {Z : RationalLie.Space G} (hZ : Z ∈ (Dynamic.centralizer ν).lie F)
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G Z.toMul).IsRepresentedBy j) :
    ∀ x ∈ LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
      ⁅Z, x⁆ = 0 → x = 0 := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom (Dynamic.Affine.centralizerScheme ν).X.hom := by
    have : IsClosedImmersion (Dynamic.Affine.centralizerHom ν).hom.hom.left :=
      Dynamic.Affine.isClosedSubgroup_centralizerHom ν
    rw [← (Dynamic.Affine.centralizerHom ν).hom.hom.w]
    infer_instance
  have : IsAffineHom
      (Dynamic.Affine.unipotentScheme (Dynamic.oppositeCocharacter ν)).X.hom := by
    have : IsClosedImmersion
        (Dynamic.Affine.unipotentHom (Dynamic.oppositeCocharacter ν)).hom.hom.left :=
      Dynamic.Affine.isClosedSubgroup_unipotentHom _
    rw [← (Dynamic.Affine.unipotentHom (Dynamic.oppositeCocharacter ν)).hom.hom.w]
    infer_instance
  obtain ⟨T, j, hj, hr⟩ := ht
  rw [SubgroupFunctor.lie_eq_range _ F _ (Dynamic.Affine.isRepresentedBy_centralizerHom ν)]
    at hZ
  obtain ⟨z, rfl⟩ := hZ
  have h0 : Gm.powerHom (Spec (CommRingCat.of F)) 0 = 0 := by
    rw [Gm.powerHom_apply, zero_smul]
  have hz : Lie.targetMapLinear (Dynamic.Affine.centralizerHom ν) F z ∈ weightSpace ν 0 := by
    rw [← h0, ← range_centralizerHom ν]
    exact LinearMap.mem_range_self _ z
  obtain ⟨hn, hm⟩ := leviBracket hG ν _ rfl z
  rw [range_unipotentHom] at hn
  rw [range_unipotentHom] at hm
  simp only [positiveWeights, weightSpace_opposite] at hm
  obtain ⟨hker, -, -⟩ := RadicalOpposition.centralizer_det ν j hG hj _ hz hr hn hm
  intro x hx hx0
  rw [range_unipotentHom] at hx
  have hx' := hker x hx0
  rw [← h0] at hx'
  exact Submodule.disjoint_def.mp (disjoint_zero_sup ν) x hx' (Submodule.mem_sup_left hx)

/-- Regularity of a rational vector in a chart is preserved by the adjoint action of a
rational point. -/
theorem Chart.RegularIn.smul {S T : Set D.I} {M : Chart S P} {z : RationalLie.Space M.G}
    (h : M.RegularIn T z) (m : rationalPoints M.G) : M.RegularIn T (m • z) := by
  obtain ⟨X, g, hX, hg⟩ := h
  refine ⟨X, g * (GaloisPoint.extend F K M.G (AffineWeil.sectionsCoeffEquiv F M.G m))⁻¹, hX, ?_⟩
  rw [GeometricLie.extend_smul]
  change adjoint M.G K _ (adjoint M.G K _ _) = _
  rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one, hg]

open LeviDescentActual in
/-- For a vector `z` of the Lie algebra of a representative `L` of the centralizer of a
cocharacter `ν` whose image is regular in a chart, and for every rational point `m` of `L`,
the image of `Ad(m⁻¹) z` acts injectively on the Lie algebra of the dynamic unipotent
subgroup of `ν`. -/
theorem Chart.radical_injective_of_regularIn {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (C : Chart R P)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ C.G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l) (z : RationalLie.Space L)
    (hz : C.RegularIn R (Lie.targetMapLinear l F z)) (m : rationalPoints L) :
    ∀ x ∈ LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
      ⁅Lie.targetMapLinear l F (m⁻¹ • z), x⁆ = 0 → x = 0 := by
  have hZ : Lie.targetMapLinear l F (m⁻¹ • z) ∈ (Dynamic.centralizer ν).lie F := by
    rw [SubgroupFunctor.lie_eq_range _ F l hl]
    exact LinearMap.mem_range_self _ _
  have hreg : C.RegularIn R (Lie.targetMapLinear l F (m⁻¹ • z)) := by
    have h := smul_targetMapLieHom l m⁻¹ z
    change _ = Lie.targetMapLinear l F (m⁻¹ • z) at h
    rw [← h]
    exact hz.smul _
  exact radical_injective_of_maximalTorus C.redG ν hZ
    (C.exists_maximalTorus_of_regularIn hp hr hreg)

end Langlands.Endoscopy.Weighted.Facet
