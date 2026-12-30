import Langlands.Endoscopy.LieTrace.OrdinaryModelBase
import Langlands.Endoscopy.LieTrace.OrdinaryToralChart
import Langlands.Endoscopy.Weighted.DiagramWeylChangeIdentities
import Langlands.Endoscopy.Weighted.ScalarChartPoints
import Langlands.Endoscopy.Weighted.OrdinaryChart

/-! # Cocharacter coordinates at a full Levi base point -/

noncomputable section
namespace Langlands.Endoscopy

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel Weighted.GeometricLie
open GroupScheme.TorusPointsTensorGalois LieTrace Weighted.DiagramWeylChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

section Tower

variable {L : Type} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {s : S.toGrp ⟶ G} {j : T.toGrp ⟶ G} {g : Points K G}
  {e : baseChanged F K S ≅ baseChanged F K T} {f : baseChanged F L S ≅ baseChanged F L T}

/-- Two conjugations by corresponding points in a tower give equal evaluations
of all characters on the transported cocharacters. -/
theorem Weighted.GeometricLie.ConjugatesTori.tower_pairing [Infinite K] [Mono j.hom.hom]
    (h : ConjugatesTori K s j g e) (h' : ConjugatesTori L s j (GaloisPoint.relativeExtend F K L G g) f)
    (ν : cocharacterLattice (baseChanged F K S)) (χ : characterLattice (baseChanged F L T)) :
    latticePairing _ χ (cocharacterLattice.towerExtension F K L T (cocharacterLattice.congr e ν)) =
      latticePairing _ χ (cocharacterLattice.congr f (cocharacterLattice.towerExtension F K L S ν)) := by
  apply ScalarPoints.pairing_of_atUnit K
  intro u
  apply (cancel_mono j.hom.hom).mp
  have hj (t : Points K T.toGrp) : GaloisPoint.relativeExtend F K L T.toGrp t ≫ j.hom.hom =
      GaloisPoint.relativeExtend F K L G (t ≫ j.hom.hom) := Category.assoc _ _ _
  have hs (t : Points K S.toGrp) : GaloisPoint.relativeExtend F K L S.toGrp t ≫ s.hom.hom =
      GaloisPoint.relativeExtend F K L G (t ≫ s.hom.hom) := Category.assoc _ _ _
  rw [ScalarPoints.extend_atUnit, hj, h.atUnit, h'.atUnit, ScalarPoints.extend_atUnit, hs,
    map_mul, map_mul, map_inv]

end Tower

namespace Weighted.FullLevi.CoordinateModel

open Nonstandard Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.Nonstandard
open SplittingFieldLift DiagramLieCoverTorus toralCoordinate
open scoped ValuativeRel

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {A : DiagramPinned F K} {ρ : Γ →* A.datum.datum.Aut}
    {hG : IsConnectedReductive A.group} {B : IntegralModel ↥𝒪[F] F A.group}
    {hB : IsReductive B.group} {φ : SeparableClosure F ≃ₐ[F] K}
    {R : CoordinateModel A hG B hB π ρ φ (RootPairing.Equiv.id A.datum.datum)}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {w : V ≃ₗ[ℝ] RealCocharacters A.datum} {U : LocalLieFamily R.levi w}
    {b : RegularParameter π ρ Set.univ} {X : ToralPoint A.datum K}
    (D : U.OrdinaryChart b (pointTransport φ X))

local notation "Ω" => SeparableClosure F
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The diagonalizer in the original pinning and coefficient field. -/
def diagonalizer : Points K A.group := Lie.affineMap A.group φ.toAlgHom (R.m⁻¹ * (show Points Ω A.group from D.g))

theorem diagonalizes : adjoint A.group K (diagonalizer D) (extend K A.group (U.y b)).val =
    vec A.pin X := by
  have hT : IsTorus A.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, A.pin.isSplitTorus⟩
  have : IsAffineHom A.pin.torus.toGrp.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hd : R.levi.Diagonalizes (U.y b) (pointTransport φ X) D.g :=
    ⟨D.z.ξ, D.hz ▸ D.z.tangent, D.hg⟩
  have ha := ConjugatesTori.adjoint_chartVector R.conjugates (sepPin φ A.pin).isSplitTorus
    R.Q.isSplitTorus (leviCoordinates R.Q.toSplitPinning R.E).weight
    (coordinates (RootPairing.Equiv.id A.datum.datum) φ X)
  rw [R.weight, vec_coordinates (A := A) (L := RootPairing.Equiv.id A.datum.datum) (φ := φ)] at ha
  let g : Points Ω A.group := D.g
  let y : RationalLie.Space A.group := U.y b
  have he : adjoint A.group Ω g (extend Ω A.group y).val =
      chartVector (T := R.Q.torus) R.Q.inclusion R.Q.isSplitTorus
        (leviCoordinates R.Q.toSplitPinning R.E).weight
          (coordinates (RootPairing.Equiv.id A.datum.datum) φ X) := LocalLevi.diagonalizes_iff.mp hd
  have h : adjoint A.group Ω (R.m⁻¹ * g) (extend Ω A.group y).val =
      lieKernelMapLinear A.group φ.symm.toAlgHom (vec A.pin X) := by
    rw [map_mul, Module.End.mul_apply, he, ← ha, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  have hm := congrArg (lieKernelMapLinear A.group φ.toAlgHom) h
  change lieKernelMapLinear A.group _ (adjoint A.group Ω _
    (lieKernelMapLinear A.group (Algebra.ofId F Ω) y)) = _ at hm
  rw [adjoint_naturality, lieKernelMapLinear_ofId] at hm
  refine hm.trans ?_
  apply Additive.toMul.injective
  change lieKernelMap A.group φ.toAlgHom (lieKernelMap A.group φ.symm.toAlgHom _) = _
  rw [← lieKernelMap_comp, show φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id F K from
    AlgHom.ext fun x => φ.apply_symm_apply x, lieKernelMap_id]

theorem diagonalizer_extend :
    letI := fieldAlgebra φ
    letI := fieldTower φ
    GaloisPoint.relativeExtend F K Ω A.group (diagonalizer D)⁻¹ = (show Points Ω A.group from D.g)⁻¹ * R.m := by
  let := fieldAlgebra φ
  let := fieldTower φ
  rw [map_inv]
  change (Lie.affineMap A.group φ.symm.toAlgHom (Lie.affineMap A.group φ.toAlgHom
    (R.m⁻¹ * (show Points Ω A.group from D.g))))⁻¹ = _
  rw [← Lie.affineMap_comp, show φ.symm.toAlgHom.comp φ.toAlgHom = AlgHom.id F Ω from
    AlgHom.ext fun x => φ.symm_apply_apply x, Lie.affineMap_id, mul_inv_rev, inv_inv]

theorem cocharacters_eq (c : (CBC).obj D.T ≅ (CBC).obj A.pin.torus)
    (hc : ConjugatesTori K D.j A.pin.inclusion (diagonalizer D) c)
    (ν : cocharacterLattice A.pin.toSplitPinning.torus) :
    letI := fieldAlgebra φ
    letI := fieldTower φ
    D.cocharacters.symm (cocharacterLattice.towerExtension F K Ω D.T (ν ≫ c.inv)) = ν := by
  let := fieldAlgebra φ
  let := fieldTower φ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have := D.hj.1
  have he : ConjugatesTori Ω A.pin.inclusion D.j
      (GaloisPoint.relativeExtend F K Ω A.group (diagonalizer D)⁻¹) (R.t ≪≫ D.c.symm) := by
    rw [diagonalizer_extend D]
    exact conjugatesTori_trans R.conjugates (conjugatesTori_symm D.conj)
  apply A.datum.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun χ => ?_
  change A.datum.datum.toLinearMap χ _ = A.datum.datum.toLinearMap χ _
  rw [← D.pairing, LinearEquiv.apply_symm_apply]
  refine ((conjugatesTori_symm hc).tower_pairing he ν (D.characters χ)).trans ?_
  let ψ := (leviCoordinates R.Q.toSplitPinning R.E).weight χ
  have hw : R.t.hom ≫ ψ = (sepDatum φ A.pin).weightEquiv χ :=
    DFunLike.congr_fun R.weight χ
  change latticePairing _ (D.c.hom ≫ ψ) (cocharacterLattice.towerExtension F K Ω A.pin.torus ν ≫
    R.t.hom ≫ D.c.inv) = _
  rw [latticePairing_apply, Category.assoc, Category.assoc R.t.hom, D.c.inv_hom_id_assoc, hw]
  exact (cocharacterLattice.pairing_towerExtension F K Ω A.pin.torus χ ν).trans (by
    change latticePairing _ χ ν = A.pin.toSplitPinning.rootDatum.toLinearMap χ ν
    rw [A.pin.toSplitPinning.isRootDatum.1]
    rfl)

variable [IsAlgClosure F K]

theorem diagonalizer_conjugates (hr : ToralRegular X) :
    ∃ c : (CBC).obj D.T ≅ (CBC).obj A.pin.torus,
      ConjugatesTori K D.j A.pin.inclusion (diagonalizer D) c := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hmem := (mem_iff_vec A.pin X (U.y b)).mpr ⟨diagonalizer D, diagonalizes D⟩
  obtain ⟨c, hc, -⟩ := (regularToralStabilizer A.pin X hr _ hmem).2
    D.T D.j D.hj (tangent A.pin X) (coord_tangent A.pin X) (diagonalizer D) (diagonalizes D)
  exact ⟨c, hc⟩

open private OrdinaryToralChart.conj_of_inverse from Langlands.Endoscopy.LieTrace.OrdinaryToralChart
open GroupScheme.StarActionIndependence

/-- The chart for the original pinning uses the same rational centralizer
and the inverse of the diagonalizing isomorphism over `K`. -/
def toralChart (hr : ToralRegular X) (c : (CBC).obj D.T ≅ (CBC).obj A.pin.torus)
    (hc : ConjugatesTori K D.j A.pin.inclusion (diagonalizer D) c) :
    OrdinaryToralChart A.pin X (U.y b) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hmem := (mem_iff_vec A.pin X (U.y b)).mpr ⟨diagonalizer D, diagonalizes D⟩
  let Z : RegularChart (G := A.group) (U.y b) :=
    ⟨D.T, D.j, D.hm, D.hj, regularTorus_of_toral A.pin hr hmem,
      elementCentralizerTangentFactor (U.y b).toMul D.j D.hj,
      targetMap_elementCentralizerTangentFactor (U.y b).toMul D.j D.hj⟩
  let e : A.pin.toSplitPinning.torus ≅ (CBC).obj Z.T := c.symm
  have he : IsConjugatingIso A.pin Z.i (diagonalizer D)⁻¹ e :=
    OrdinaryToralChart.conj_of_inverse (p := A.pin) Z _ c hc
  have hpoint := (Z.geometricPoint_iff he (tangent A.pin X)).mpr
    (by rw [inv_inv]; exact diagonalizes D)
  refine ⟨Z, (diagonalizer D)⁻¹, e, he, fun χ => ?_⟩
  rw [← hpoint, ← coord_tangent A.pin X χ, characterValue_comp]
  change (characterValue χ (((tangent A.pin X).val ≫ (CommGroupScheme.groupHom e.hom).hom.hom) ≫
    (CommGroupScheme.groupHom e.inv).hom.hom) : DualNumber K).snd = _
  rw [← comp_groupHom_comp, Iso.hom_inv_id]
  change (characterValue χ ((tangent A.pin X).val ≫ 𝟙 _) : DualNumber K).snd = _
  rw [Category.comp_id]
  rfl

end Weighted.FullLevi.CoordinateModel
end Langlands.Endoscopy
