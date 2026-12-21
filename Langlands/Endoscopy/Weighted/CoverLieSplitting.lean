import Langlands.Endoscopy.Weighted.CoverLieProjection
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.CentralIsogeny.KernelTorsion
import Langlands.GroupScheme.Lie.SubgroupLieIdeal
import Langlands.GroupScheme.Dynamic.RingWeightLift
import Langlands.Algebra.ReductiveCenterProjection

/-! # The differential of the simply connected derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace CoverDifferential

variable {F : Type u} [Field F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {d : D ⟶ G} {π : H ⟶ D}

/-- The exponent of the finite kernel kills every tangent in the kernel.
In characteristic zero this forces the tangent to vanish. -/
theorem bijective [IsAffineHom D.X.hom] [Smooth H.X.hom] [Smooth D.X.hom]
    (h : IsCentralIsogeny π) : Function.Bijective (Lie.targetMapLinear π F) := by
  suffices hi : Function.Injective (Lie.targetMapLinear π F) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Lie.finrank_kernel_eq_of_isogeny π h.isIsogeny)).mp hi⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one_kernel
  have hx : X.toMul.val ≫ π.hom.hom = 1 :=
    congrArg (fun Y : Space D => Y.toMul.val) hX
  obtain ⟨a, ha⟩ := (mem_range_kernelι_iff π _).mpr hx
  change a ≫ (kernelι π).hom.hom = X.toMul.val at ha
  have hk : n • X = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change X.toMul.val ^ n = 1
    rw [← ha, ← MonObj.pow_comp, he, MonObj.one_comp]
  rw [← Nat.cast_smul_eq_nsmul F] at hk
  exact (smul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Conjugation changes a tangent by a differential from the covering group.
On dual numbers the difference is a commutator. -/
theorem properties (h : IsSimplyConnectedDerivedCover d π) :
    Function.Injective (Lie.targetMapLinear (π ≫ d) F) ∧
    ∀ (g : rationalPoints G) (X : Space G),
      g • X - X ∈ LinearMap.range (Lie.targetMapLinear (π ≫ d) F) := by
  have := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  have := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
  have := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have := h.isDerivedSubgroup.isRepresentedBy.1
  have hp := bijective h.isSimplyConnectedCover.isCentralIsogeny
  rw [Lie.targetMapLinear_comp]
  refine ⟨(Lie.targetMapLinear_injective d F).comp hp.1, ?_⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp.2)]
  intro g X
  apply (Lie.mem_range_targetMapLinear_iff h.isDerivedSubgroup.isRepresentedBy _).mpr
  exact derivedSubgroup_containsCommutators G _
    (Lie.constant G (AffineWeil.sectionsCoeffEquiv F G g)) X.toMul.val

/-- A central bracket on the image can be tested against just the image.
The covering Lie algebra has trivial radical. -/
theorem eq_zero {i : H ⟶ G} (hH : IsSemisimple H)
    (hi : Function.Injective (Lie.targetMapLinear i F)) (X : Space H)
    (hc : ∀ Y : Space G, ⁅Lie.targetMapLinear i F X, Y⁆ = 0) : X = 0 := by
  have hr : LieAlgebra.HasTrivialRadical F (Space H) := Lie.semisimpleLieAlgebraCharZero F H hH
  have hx : X ∈ LieAlgebra.center F (Space H) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro Y
    rw [← lie_skew, neg_eq_zero]
    apply hi
    rw [Lie.targetMapLinear_lie, hc, map_zero]
  have hm := LieAlgebra.center_le_radical F (Space H) hx
  rw [LieAlgebra.HasTrivialRadical.radical_eq_bot] at hm
  exact (LieSubmodule.mem_bot _).mp hm

open scoped Matrix

omit [CharZero F] in
private theorem infinitesimal {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    let w := fun j => algebraMap F (DualNumber F) (v j)
    (fun j => TrivSqZeroExt.snd (((Matrix.mulVec (1 + GeneralLinear.DualNumber.epsilonMatrix B) w - w) : Fin n → DualNumber F) j)) =
      B *ᵥ v := by
  intro w
  rw [Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
  funext j
  simp [Matrix.mulVec, dotProduct, w, TrivSqZeroExt.snd_sum,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul]

omit [CharZero F] in
/-- Differentiate the commutator with a variable first argument on dual numbers.
Taking the infinitesimal coefficient returns a vector in the derived tangent space. -/
theorem lie_mem [LocallyOfFiniteType G.X.hom] [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom] (hd : IsDerivedSubgroup d) (X Y : Space G) :
    ⁅X,Y⁆ ∈ LinearMap.range (Lie.targetMapLinear d F) := by
  let c := Lie.finiteCoordinates G
  let e := c.equiv (CommAlgCat.of (CommRingCat.of F) (CommRingCat.of F))
  let A := CommAlgCat.of (CommRingCat.of F) (DualNumber F)
  let y := lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) Y
  have hm : adjoint G A X.toMul.val y - y ∈ (derivedSubgroup G).lie A :=
    derivedSubgroup_containsCommutators G _ (Lie.constant G X.toMul.val) y.toMul.val
  have hf := (derivedSubgroup G).linearFunctional_coordinates_mem_lie c d hd.isRepresentedBy
    A hm (TrivSqZeroExt.sndHom F F)
  have he : (fun j => TrivSqZeroExt.snd (c.equiv A (adjoint G A X.toMul.val y - y) j)) =
      e ⁅X,Y⁆ := by
    have hc : (Lie.adjointRepresentation c).tangentMatrix F X.toMul *ᵥ e Y = e ⁅X,Y⁆ :=
      Lie.adjointDifferentialLieHom_apply_bracket c X Y
    rw [← hc]
    let f : CommAlgCat.of (CommRingCat.of F) (CommRingCat.of F) ⟶ A :=
      CommAlgCat.ofHom (Algebra.ofId (CommRingCat.of F) A)
    have hy : c.equiv A y = fun j => algebraMap F (DualNumber F) (e Y j) :=
      c.naturality f Y
    have ha := Lie.adjointRepresentation_affineAction c A X.toMul.val y
    rw [MatrixRepresentation.affineAction_apply, MatrixRepresentation.affineMatrix_eq_matrixUnit] at ha
    rw [map_sub, ← ha, hy]
    exact infinitesimal _ _
  change (fun j => TrivSqZeroExt.snd (c.equiv A (adjoint G A X.toMul.val y - y) j)) ∈ _ at hf
  rw [he] at hf
  obtain ⟨Z, hZ, h⟩ := hf
  rw [← e.injective h]
  rwa [(derivedSubgroup G).lie_eq_range _ d hd.isRepresentedBy] at hZ

/-- In characteristic zero the image of the differential complements the centre. -/
theorem complement (hG : IsConnectedReductive G) (h : IsSimplyConnectedDerivedCover d π) :
    IsCompl (LinearMap.range (Lie.targetMapLinear (π ≫ d) F))
      (LieAlgebra.center F (Space G) : Submodule F (Space G)) := by
  have := hG.smooth
  have := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  have := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
  have := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have : LieAlgebra.HasCentralRadical F (Space G) := Lie.hasCentralRadical_of_isConnectedReductive G hG
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rintro _ ⟨Y, rfl⟩ hc
    have hz := (LieModule.mem_maxTrivSubmodule F (Space G) (Space G) _).mp hc
    have hY := eq_zero h.isSimplyConnectedCover.isSimplyConnected.isSemisimple (properties h).1 Y
      (fun Z => by rw [← lie_skew, hz, neg_zero])
    rw [hY, map_zero]
  · apply top_unique
    have hd := Langlands.Algebra.isCompl_center_derived (k := F) (L := Space G)
    rw [← hd.symm.sup_eq_top]
    refine sup_le_sup ?_ le_rfl
    rw [LieAlgebra.coe_derivedSeries_one_eq, Lie.targetMapLinear_comp,
      LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (bijective h.isSimplyConnectedCover.isCentralIsogeny).2)]
    apply Submodule.span_le.mpr
    rintro _ ⟨X,Y,rfl⟩
    exact lie_mem h.isDerivedSubgroup X Y

end CoverDifferential
end Langlands.Endoscopy.Weighted.RationalLie
