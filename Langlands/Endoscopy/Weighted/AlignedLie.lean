import Langlands.Endoscopy.Weighted.LeviPreimageDescent
import Langlands.Endoscopy.Weighted.ScalarDiscriminant
import Langlands.Endoscopy.Weighted.CoverIntegrability
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Transport of Lie regularity over a common Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LeviPreimage
open GroupScheme RationalLie GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G H M : GroupScheme (Spec (CommRingCat.of F))} {i : M ⟶ G} {j : M ⟶ H}

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "ℂ₀" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance [IsAffineHom G.X.hom] : IsAffineHom ((𝔹).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))

/-- The two ambient groups are compared over the extension field. The
map between the two base changes of the Levi is the identity. -/
def extension (e : (𝔹).obj H ≅ (𝔹).obj G) (he : (𝔹).map j ≫ e.hom = (𝔹).map i) :
    LeviExtension j ((𝔹).map i) where
  ambient := e
  levi := Iso.refl _
  square := by rw [he, Iso.refl_hom, Category.id_comp]

private theorem image (e : (𝔹).obj H ≅ (𝔹).obj G) (he : (𝔹).map j ≫ e.hom = (𝔹).map i)
    (x : lieKernel M F) :
    Lie.targetMap e.hom K (Lie.kernelFieldExtension (K := K) H (Lie.targetMap j F x)) =
      Lie.kernelFieldExtension (K := K) G (Lie.targetMap i F x) := by
  rw [Lie.kernelFieldExtension_target, Lie.kernelFieldExtension_target,
    ← Lie.targetMap_comp_apply, he]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- In geometric Lie coordinates the two inclusions give the same vector. -/
private theorem coordinates (e : (𝔹).obj H ≅ (𝔹).obj G) (he : (𝔹).map j ≫ e.hom = (𝔹).map i)
    (x : Space M) :
    (extension e he).lieCoordinates (Additive.ofMul (Lie.kernelFieldExtension (K := K) G
      (Lie.targetMap i F x.toMul))) =
      lieKernelMapLinear H (Algebra.ofId F K) (Lie.targetMapLinear j F x) := by
  rw [← image e he]
  exact (extension e he).lieCoordinates_lie (Lie.targetMapLinear j F x)

private theorem coeff (x : Space G) :
    Lie.kernelBaseChangeLieEquiv F K G
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G x.toMul)) =
      lieKernelMapLinear G (Algebra.ofId F K) x := by
  apply Additive.toMul.injective
  exact MulEquiv.apply_symm_apply (Lie.kernelBaseChangeEquiv F K G K) _

/-- The differential comparison on Lie algebras with coefficients in `K`. -/
def comparison (e : (𝔹).obj H ≅ (𝔹).obj G) (he : (𝔹).map j ≫ e.hom = (𝔹).map i) :
    Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel H K) :=
  (Lie.kernelBaseChangeLieEquiv F K G).symm.trans (extension e he).lieCoordinates

theorem comparison_apply (e : (𝔹).obj H ≅ (𝔹).obj G) (he : (𝔹).map j ≫ e.hom = (𝔹).map i)
    (x : Space M) :
    comparison e he (lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear i F x)) =
      lieKernelMapLinear H (Algebra.ofId F K) (Lie.targetMapLinear j F x) := by
  rw [← coeff, comparison, LieEquiv.trans_apply, LieEquiv.symm_apply_apply]
  exact coordinates e he x

theorem Aligned.discriminant (a : Aligned K i j) (x : Space M) :
    lieDiscriminant F (Lie.targetMapLinear i F x) = lieDiscriminant F (Lie.targetMapLinear j F x) := by
  obtain ⟨e, he⟩ := a
  have h : (𝔹).map j ≫ e.symm.hom = (𝔹).map i := by rw [← he, Category.assoc, Iso.symm_hom,
    Iso.hom_inv_id, Category.comp_id]
  apply (algebraMap F K).injective
  rw [← discriminant_extend, ← discriminant_extend, ← comparison_apply e.symm h,
    LeviDiscriminant.lieDiscriminant_lieEquiv]

set_option synthInstance.maxHeartbeats 150000 in
theorem Aligned.central (a : Aligned K i j) (x : Space M)
    (hc : ∀ y : Additive (lieKernel G K),
      ⁅lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear i F x), y⁆ = 0)
    (z : Space H) : ⁅Lie.targetMapLinear j F x, z⁆ = 0 := by
  obtain ⟨e, he⟩ := a
  have h : (𝔹).map j ≫ e.symm.hom = (𝔹).map i := by rw [← he, Category.assoc, Iso.symm_hom,
    Iso.hom_inv_id, Category.comp_id]
  let f := comparison e.symm h
  obtain ⟨y, hy⟩ := f.surjective (lieKernelMapLinear H (Algebra.ofId F K) z)
  change comparison e.symm h y = _ at hy
  apply Lie.lieKernelMapLinear_base_injective F K H
  rw [map_zero, Lie.lieKernelMapLinear_lie, ← hy, ← comparison_apply e.symm h,
    ← LieEquiv.map_lie, hc]
  exact map_zero f.toLinearEquiv

/-- The torus is obtained by descending the full centralizer. This requires
no descent of the ambient isomorphism. -/
theorem Aligned.regular (a : Aligned K i j) (hG : IsConnectedReductive G) (x : Space M)
    (hx : RegularTorus (Lie.targetMapLinear i F x)) : RegularTorus (Lie.targetMapLinear j F x) := by
  refine ⟨(a.discriminant x).symm.trans_ne hx.1, ?_⟩
  obtain ⟨e, he⟩ := a
  have h : (𝔹).map j ≫ e.symm.hom = (𝔹).map i := by rw [← he, Category.assoc, Iso.symm_hom,
    Iso.hom_inv_id, Category.comp_id]
  obtain ⟨T, t, ht, hc⟩ := hx.2
  have : Smooth G.X.hom := hG.smooth
  have hmax := (maximalTorusBaseChange F K G T t ht.1 ht.2.1).mp ht
  let X := Lie.kernelFieldExtension (K := K) H (Lie.targetMap j F x.toMul)
  have h₀ : (Lie.elementCentralizer ((𝔹).obj H) X).IsRepresentedBy ((𝔹).map t ≫ e.hom) := by
    rw [← Lie.elementCentralizer_comap_iso e.symm X, image e.symm h, Lie.elementCentralizer_fieldBaseChange]
    exact (hc.baseChange (algebraBaseMap F K)).comp_iso e
  obtain ⟨D, d, hd, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable H (Lie.targetMap j F x.toMul)
  have hd' : (Lie.elementCentralizer ((𝔹).obj H) X).IsRepresentedBy ((𝔹).map d) := by
    rw [Lie.elementCentralizer_fieldBaseChange]
    exact hd.baseChange (algebraBaseMap F K)
  let E := hd'.isoOfIsRepresentedBy h₀
  have hE : E.hom ≫ ((𝔹).map t ≫ e.hom) = (𝔹).map d := hd'.isoOfIsRepresentedBy_hom_comp h₀
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  have hcomm : IsCommMonObj D.X := by
    apply isCommMonObj_of_baseChange (algebraBaseMap F K) D
    have : IsCommMonObj ((𝔹).obj T.toGrp).X := ((ℂ₀).obj T).comm
    apply (isCommMonObj_iff_isMulCommutative _).2
    intro V
    refine ⟨⟨fun v w => ?_⟩⟩
    apply (isoPointsEquiv E V).injective
    rw [map_mul, map_mul, mul_comm]
  let T' : CommGroupScheme (Spec (CommRingCat.of F)) := { D with comm := hcomm }
  refine ⟨T', d, ?_, hd⟩
  apply IsMaximalTorus.of_baseChange (K := K) hcl
  change IsMaximalTorus (T := (ℂ₀).obj T') ((𝔹).map d)
  rw [← hE]
  apply (IsMaximalTorus.iso_comp_iff (T' := (ℂ₀).obj T') (T := (ℂ₀).obj T) E _).mpr
  exact hmax.comp_iso e

end Langlands.Endoscopy.Weighted.LeviPreimage
