import Langlands.Endoscopy.Weighted.CoverReductionProof
import Langlands.Endoscopy.Weighted.CoverLieProjectionProof
import Langlands.Endoscopy.Weighted.DiagonalCentralizer
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.Endoscopy.Weighted.CoverCharts
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison

/-! # Regular torus centralizers under the derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.RationalLie
open GroupScheme CentralProjection CommutingPerturbation
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace CoverDifferential
variable {F : Type u} [Field F] [CharZero F]
  {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {d : D ⟶ G} {π : H ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)

include hc in
/-- The differential is injective on arbitrary affine tests. The kernel
exponent acts invertibly on every algebra over the characteristic zero field. -/
theorem injective_coeff (A : Type u) [CommRing A] [Algebra F A] :
    Function.Injective (Lie.targetMap (π ≫ d) A) := by
  have := hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  have := hc.isDerivedSubgroup.isRepresentedBy.1
  have hi : Function.Injective (Lie.targetMapLinear π A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    obtain ⟨n, hn, he⟩ := hc.isSimplyConnectedCover.isCentralIsogeny.exists_pow_eq_one_kernel
    have hx : X.toMul.val ≫ π.hom.hom = 1 := congrArg (fun Y => Y.toMul.val) hX
    obtain ⟨a, ha⟩ := (mem_range_kernelι_iff π _).mpr hx
    change a ≫ (kernelι π).hom.hom = X.toMul.val at ha
    have hk : n • X = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      change X.toMul.val ^ n = 1
      rw [← ha, ← MonObj.pow_comp, he, MonObj.one_comp]
    rw [← Nat.cast_smul_eq_nsmul A] at hk
    have hu : IsUnit (n : A) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr
        (Nat.cast_ne_zero.mpr hn.ne' : (n : F) ≠ 0)).map (algebraMap F A)
    obtain ⟨a, ha⟩ := hu.exists_left_inv
    exact (one_smul A X).symm.trans (by rw [← ha, mul_smul, hk, smul_zero])
  have hi' : Function.Injective (Lie.targetMapLinear (π ≫ d) A) := by
    rw [Lie.targetMapLinear_comp]
    exact (Lie.targetMapLinear_injective d A).comp hi
  intro x y he
  exact Additive.ofMul.injective (hi' (a₁ := Additive.ofMul x) (a₂ := Additive.ofMul y)
    (congrArg Additive.ofMul he))

open GroupScheme.Lie in
include hc in
/-- The full scheme centralizer of a covering vector is the inverse
image of the centralizer of its differential. -/
theorem centralizer_comap (x : lieKernel H F) :
    (elementCentralizer G (targetMap (π ≫ d) F x)).comap (π ≫ d) = elementCentralizer H x := by
  ext U v
  rw [SubgroupFunctor.mem_comap, mem_elementCentralizer, mem_elementCentralizer]
  have test (A : Type u) [CommRing A] [Algebra F A] (g : AffinePoints H A) :
      Commute (constant G (g ≫ (π ≫ d).hom.hom))
        (lieKernelMap G (Algebra.ofId F A) (targetMap (π ≫ d) F x)).val ↔
      Commute (constant H g) (lieKernelMap H (Algebra.ofId F A) x).val := by
    simp only [commute_constant_iff]
    rw [lieKernelMap_target, ← targetMap_conjugation]
    exact (injective_coeff hc A).eq_iff
  exact ⟨fun h A _ _ a => (test A (a ≫ v)).mp (h A a),
    fun h A _ _ a => (test A (a ≫ v)).mpr (h A a)⟩

/-- The actual maximal torus and derived cover define its full preimage. -/
def torusChoice {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}
    (ht : IsMaximalTorus t) : AlgebraicFundamentalGroup.Choice F G := ⟨T,t,ht,D,H,d,π,hc⟩

open GroupScheme.Lie in
omit [CharZero F] [IsAffineHom G.X.hom] in
theorem central_mul (z x : lieKernel G F) (hz : elementCentralizer G z = ⊤) :
    elementCentralizer G (z * x) = elementCentralizer G x := by
  ext U v
  have h : v ∈ (elementCentralizer G z).carrier U := by rw [hz]; exact Subgroup.mem_top _
  rw [mem_elementCentralizer] at h
  rw [mem_elementCentralizer, mem_elementCentralizer]
  constructor
  · intro hzx A _ _ a
    have h₁ := (h A a).inv_right.mul_right (hzx A a)
    simpa only [map_mul, Subgroup.coe_mul, inv_mul_cancel_left] using h₁
  · intro hx A _ _ a
    rw [map_mul, Subgroup.coe_mul]
    exact (h A a).mul_right (hx A a)

include hc in
theorem toral_preimage {x : lieKernel H F}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}
    (ht : IsMaximalTorus t)
    (he : (Lie.elementCentralizer G (Lie.targetMap (π ≫ d) F x)).IsRepresentedBy t) :
    (Lie.elementCentralizer H x).IsRepresentedBy (torusChoice hc ht).scInclusion := by
  rw [← centralizer_comap hc]
  exact ⟨(torusChoice hc ht).scInclusion_isMaximalTorus.2.1.mono_overHom, by
    rw [← he.2]
    exact range_subgroupIntersectionFst_eq_comap (π ≫ d) t⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {p : Space G →ₗ[F] Space H}

include hc in
/-- Recover regularity on the cover from the vector downstairs even
when the two Lie elements agree only up to a central translation. -/
theorem regular_lift (A : CoverReduction (π ≫ d) M N) (hp : IsCoverLieProjection (π ≫ d) M N p)
    {X : Space H} {Y : Space G} (hy : RegularTorus Y)
    (hz : ∀ Z : Space G, ⁅Y - Lie.targetMapLieHom (π ≫ d) F X, Z⁆ = 0) :
    RegularTorus X := by
  let f := Lie.targetMapLieHom (π ≫ d) F
  have hs : SpansModuloCenter f := fun a => ⟨p a, hp.central a⟩
  have hd := CentralProjection.lieFactors.{u,u,u,0,0}.1 F f hp.leftInverse.injective hs
    (Y - f X) hz LieEquiv.refl Y X (sub_add_cancel Y (f X)).symm
  refine ⟨hd.symm.trans_ne hy.1, ?_⟩
  obtain ⟨T, t, ht, hr⟩ := hy.2
  let a := torusChoice hc ht
  refine ⟨a.scTorus, a.scInclusion, a.scInclusion_isMaximalTorus, toral_preimage hc ht ?_⟩
  obtain ⟨z, he⟩ := (A.lie (Y - f X)).mpr hz
  have htop : Lie.elementCentralizer G (Y - f X).toMul = ⊤ := by
    rw [← he]
    apply Lie.elementCentralizer_eq_top_of_mem_center_lie
    exact A.central _ z.toMul.val
  have heq := central_mul (Y - f X).toMul (Lie.targetMap (π ≫ d) F X.toMul) htop
  change Lie.elementCentralizer G (Y - f X + f X).toMul = _ at heq
  rw [sub_add_cancel] at heq
  rw [← heq]
  exact hr

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem regular_translate [LocallyOfFiniteType G.X.hom] {Y : Space G}
    (hy : RegularTorus Y) (g : rationalPoints G) : RegularTorus (g • Y) :=
  ⟨(LeviDescentActual.lieDiscriminant_smul_rational g Y).trans_ne hy.1,
    CommutingPerturbation.ToralCentralizer.smul hy.2 g⟩

end CoverDifferential
end Langlands.Endoscopy.Weighted.RationalLie
