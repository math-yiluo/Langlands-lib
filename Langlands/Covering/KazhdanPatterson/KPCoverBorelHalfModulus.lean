import Langlands.Covering.KazhdanPatterson.KPCoverBorelTorus
import Langlands.Covering.KazhdanPatterson.KPCoverBorelParameters
import Langlands.Global.AdelicGLBorelHaar
import Langlands.Global.AdelicGLIwasawaSummability
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # The standard Borel half modulus on the adelic diagonal -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.Global.GeneralLinearGroupPoints Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus (diagonalModulus)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Topology
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "G" => kpLinearScheme K r
local notation "fam" => family K r
local notation "B" => BlockShape.singletons r
local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)
local notation "Borel" => upperTriangularSubgroup r (Adeles K)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

private local instance : LocallyCompactSpace (upperTriangularSubgroup r (Adeles K)) :=
  (isClosed_adelicUpperTriangular K r).locallyCompactSpace

private theorem kpStandardBorel_range_iff (x : AdelicGroupPoints K G) :
    x ∈ (map K P G pStd).toMonoidHom.range ↔ adelicEquiv K r x ∈ Borel := by
  change x ∈ (SubgroupFunctor.range pStd).carrier _ ↔ _
  exact (mem_range_p_blockIndex_iff B (CommAlgCat.of K (Adeles K)) x).trans
    (BlockShape.singletons_mem_parabolic_iff (Adeles K) (adelicEquiv K r x))

set_option maxHeartbeats 1300000 in
/-- The adelic points of the standard Borel scheme are the adelic upper triangular
matrices, with their group and subspace topologies. -/
def kpStandardBorelMatrixHomeomorph : AdelicGroupPoints K P ≃ₜ* Borel := by
  let j := map K P G pStd
  let f : AdelicGroupPoints K P →* Borel :=
    ((adelicEquiv K r).toMonoidHom.comp j.toMonoidHom).codRestrict Borel
      (fun x => (kpStandardBorel_range_iff K r (j x)).mp ⟨x, rfl⟩)
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_map_of_isClosedSubgroup K pStd ((fam).isCompatible J).parabolic.isClosedSubgroup
  have hf : Continuous f :=
    (((adelicHomeomorph K r).continuous.comp j.continuous).subtype_mk _)
  have hind : IsInducing f := IsInducing.of_comp hf continuous_subtype_val
    ((adelicHomeomorph K r).toHomeomorph.isInducing.comp hj.isInducing)
  have hinj : Function.Injective f := by
    intro x y heq
    exact hj.injective ((adelicEquiv K r).injective (congrArg Subtype.val heq))
  have hsurj : Function.Surjective f := by
    intro x
    let y := (adelicEquiv K r).symm x.val
    have hy : adelicEquiv K r y ∈ Borel := by rw [MulEquiv.apply_symm_apply]; exact x.property
    obtain ⟨z, hz⟩ := (kpStandardBorel_range_iff K r y).mpr hy
    refine ⟨z, Subtype.ext ?_⟩
    change adelicEquiv K r (j z) = x.val
    rw [show j z = y from hz, MulEquiv.apply_symm_apply]
  let e := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hcancel : (f : AdelicGroupPoints K P → Borel) ∘ e.symm = id :=
    funext e.apply_symm_apply
  refine
    { toMulEquiv := e
      continuous_toFun := hf
      continuous_invFun := hind.continuous_iff.mpr ?_ }
  change Continuous (f ∘ e.symm)
  rw [hcancel]
  exact continuous_id

@[simp]
theorem kpStandardBorelMatrixHomeomorph_val (x : AdelicGroupPoints K P) :
    (kpStandardBorelMatrixHomeomorph K r x).val = adelicEquiv K r (map K P G pStd x) := rfl

omit [NumberField K] in
private theorem kpStandardBorel_connectedSpace : ConnectedSpace (P).X.left := by
  let hG := (fam).connectedReductive
  let := hG.smooth
  let := hG.connectedSpace
  let : Mono (pStd).hom.hom.left := ((fam).isCompatible J).parabolic.isClosedSubgroup.mono
  obtain ⟨ζ, _, hP, _⟩ := ((fam).isCompatible J).realization
  exact DynamicConnected.connectedSpace_of_isRepresentedBy_parabolic G
    (CommGroupScheme.groupHom ζ ≫ (fam).i) ⟨Over.mono_of_mono_left _, hP⟩

set_option maxHeartbeats 1300000 in
/-- On diagonal matrices, the standard Borel's half-modulus height is the square root
of the positive-root modulus product. -/
theorem kpStandardBorel_heightPower_halfModulus_diagonal
    (x : AdelicGroupPoints K G) (t : Fin r → Ideles K)
    (hx : adelicEquiv K r x = diagonalMatrixUnits (Adeles K) t) :
    (hK).heightPower (halfModulusParameter K P) x =
      ((∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ borelRho r i : ℝ) : ℂ) := by
  let e := kpStandardBorelMatrixHomeomorph K r
  let q := e.symm (borelDiagonal K r t)
  let : LocallyCompactSpace (AdelicGroupPoints K P) := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have hq : e q = borelDiagonal K r t := e.apply_symm_apply _
  have hq' : map K P G pStd q = x := by
    apply (adelicEquiv K r).injective
    rw [← kpStandardBorelMatrixHomeomorph_val, hx]
    exact congrArg Subtype.val hq
  rw [← hq', IsIwasawaCompact.heightPower, (hK).height_map]
  change (fam).halfModulus J q = _
  rw [(fam).halfModulus_eq_sqrt_modularCharacter J (kpStandardBorel_connectedSpace K r),
    ← Langlands.Aubert.General.modularCharacter_continuousMulEquiv e q, hq,
    adelicBorelDiagonal_modularCharacter]
  apply congrArg Complex.ofReal
  rw [diagonalModulus_eq_exp_sum, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (IdeleAbsoluteValue.full_pos K (t i)))]
  congr 1
  ring

variable {K r} {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)

/-- The scheme half modulus and the matrix half modulus agree on the rational
power-center subgroup of the cover. -/
theorem kpStandardBorel_heightPower_halfModulus_rationalPowerCenter
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
    (x : kpRationalPowerCenterSubgroup D c σ) :
    (hK).heightPower (halfModulusParameter K P) (kpCoverProjection D x) =
      (kpRationalPowerCenterHalfModulus D c σ hσ x : ℂ) := by
  obtain ⟨t, ht⟩ := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ x.property
  have hx : adelicEquiv K r (kpCoverProjection D x) = diagonalMatrixUnits (Adeles K) t :=
    ((adelicEquiv K r).apply_symm_apply (kpNumberFieldAdelicProjection D x)).trans ht.symm
  rw [kpStandardBorel_heightPower_halfModulus_diagonal K r _ t hx]
  exact (borelHalfModulus_of_map_eq_diagonal _ ht.symm).symm

end Langlands.KazhdanPatterson
