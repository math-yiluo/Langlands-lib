import Langlands.Endoscopy.Weighted.FacetBase
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.LocalField.ValuativeInfinite
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.RootKernelReflection
import Langlands.GroupScheme.Rational.RootFactorPairConsequences
import Langlands.GroupScheme.Dynamic.UnipotentAdjointNilpotent

/-! # A reduction of `Chart.Special` to reflection data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F

/-- Every element of the reflection subgroup lies in the full fixer of the position. -/
theorem reflectionGroup_le_fixer (v : ToralPoint D ℚ) :
    C.reflectionGroup v ≤ C.fixer v :=
  (Subgroup.closure_le _).mpr fun _ hg => hg.1

theorem fixes_of_mem_reflectionGroup {v : ToralPoint D ℚ} {g : rationalPoints C.G}
    (hg : g ∈ C.reflectionGroup v) : C.Fixes v g :=
  C.reflectionGroup_le_fixer v hg

/-- A reduction of specialness to reflection data: a maximal split torus
in the apartment together with one normalizing reflection representative per
relative root, all lying in the reflection subgroup, makes the position
special. -/
theorem special_of_reflectionData (v : ToralPoint D ℚ)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (hmax : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    [IsAffineHom C.G.X.hom] [Mono a.hom.hom.left]
    (Dr : RelativeRootReflectionData a)
    (hD : ∀ α, (Dr.representative α).val ∈ C.reflectionGroup v) : C.Special v := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  refine ⟨T, inferInstance, a, hmax, hsub, fun n hn => ?_⟩
  have hsplit := hmax.isSplitSubtorus
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F C.G C.redG T a hsplit
  have hnN : n ∈ normalizerPoints a := by
    rw [hN]
    exact hn
  have hroot : HasRelativeRootSystem a := relativeRootSystem F C.G C.redG T a hmax
  have hT := hsplit.1
  have hgen := Dr.closure_representatives_eq_top hT (hroot.finite_relativeRoots a hT) hroot
  have hsurj := Dr.subgroupRelativeWeylMap_surjective_of_generation hgen (C.reflectionGroup v) hD
  obtain ⟨h, hh, z, hz, hnz⟩ := (subgroupRelativeWeylMap_surjective_iff a _).mp hsurj ⟨n, hnN⟩
  refine ⟨h, hh, C.fixes_of_mem_reflectionGroup hh, fun s => ?_⟩
  rw [hZ, Subgroup.mem_centralizer_iff] at hz
  have hzs : rationalPoints.map a s * z = z * rationalPoints.map a s :=
    hz _ (SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩)
  have hc : z * rationalPoints.map a s * z⁻¹ = rationalPoints.map a s := by
    rw [← hzs, mul_inv_cancel_right]
  change (n : rationalPoints C.G) = h * z at hnz
  calc n * rationalPoints.map a s * n⁻¹
      = h * (z * rationalPoints.map a s * z⁻¹) * h⁻¹ := by rw [hnz]; group
    _ = h * rationalPoints.map a s * h⁻¹ := by rw [hc]

/-- Specialness from opposite factor pairs: a maximal split torus in the apartment
together with, for every relative root `α`, a nonidentity rational point `x` of the root
subgroup of `α` and an opposite factor pair `(u, u')` of `x` in the root subgroup of `-α`,
where `x`, `u` and `u'` all fix the position, makes the position special. -/
theorem special_of_oppositeFactorPairs (v : ToralPoint D ℚ)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (hmax : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hpair : haveI : Mono a.hom.hom.left := hmax.isSplitSubtorus.mono
      haveI : IsAffineHom C.G.X.hom := C.redG.isAffineHom
      ∀ α ∈ relativeRoots a,
      ∃ x ∈ (RelativeRoot.subgroup a α).carrier (Over.mk (𝟙 _)), x ≠ 1 ∧ C.Fixes v x ∧
        ∃ p, RelativeRoot.IsOppositeFactorPair a α x p ∧ C.Fixes v p.1 ∧ C.Fixes v p.2) :
    C.Special v := by
  have : Mono a.hom.hom.left := hmax.isSplitSubtorus.mono
  have : IsAffineHom C.G.X.hom := C.redG.isAffineHom
  have : Smooth C.G.X.hom := C.redG.smooth
  have hT := hmax.isSplitSubtorus.1
  have hgen : ∀ y, C.Fixes v y → ∀ β : characterLattice T, β ≠ 0 →
      y ∈ (RelativeRoot.subgroup a β).carrier (Over.mk (𝟙 _)) → y ∈ C.reflectionGroup v :=
    fun y hy β hβ hyβ => Subgroup.subset_closure
      ⟨hy, Dynamic.isNilpotent_adjoint_sub_one_of_mem_rootSubgroup a hT hβ hyβ⟩
  have hex : ∀ α : relativeRoots a, ∃ n : normalizerPoints a,
      weylAction a n α.val = -α.val ∧
        n.val ∈ (RelativeRoot.kernelCentralizer a α.val).carrier (Over.mk (𝟙 _)) ∧
        n.val ∈ C.reflectionGroup v := by
    intro α
    obtain ⟨x, hx, hx1, hxv, p, hp, hp1, hp2⟩ := hpair α.val α.property
    have hneg : -α.val ≠ 0 := neg_ne_zero.mpr α.property.1
    exact ⟨⟨p.1 * x * p.2, hp.2.2⟩, hp.weylAction_eq_neg a hT α.property.1 hx hx1,
      hp.mem_kernelCentralizer a hx,
      (C.reflectionGroup v).mul_mem ((C.reflectionGroup v).mul_mem
        (hgen _ hp1 _ hneg hp.1) (hgen _ hxv _ α.property.1 hx)) (hgen _ hp2 _ hneg hp.2.1)⟩
  choose n hflip hc hn using hex
  exact C.special_of_reflectionData v hmax hsub
    (RelativeRootReflectionData.ofKernelCentralizingRepresentatives a hT n hflip hc) hn

/-- Specialness from integral opposite factor pairs: if every integral point of a model
fixes the position, it suffices to find the root-subgroup points and their opposite factor
pairs among the integral points. -/
theorem special_of_integralOppositeFactorPairs (v : ToralPoint D ℚ)
    (M : IntegralModel ↥𝒪[F] F C.G) (hM : ∀ g ∈ M.integralPoints, C.Fixes v g)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (hmax : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hpair : haveI : Mono a.hom.hom.left := hmax.isSplitSubtorus.mono
      haveI : IsAffineHom C.G.X.hom := C.redG.isAffineHom
      ∀ α ∈ relativeRoots a,
      ∃ x ∈ (RelativeRoot.subgroup a α).carrier (Over.mk (𝟙 _)), x ≠ 1 ∧ x ∈ M.integralPoints ∧
        ∃ p, RelativeRoot.IsOppositeFactorPair a α x p ∧ p.1 ∈ M.integralPoints ∧
          p.2 ∈ M.integralPoints) :
    C.Special v := by
  refine C.special_of_oppositeFactorPairs v hmax hsub fun α hα => ?_
  obtain ⟨x, hx, hx1, hxM, p, hp, hp1, hp2⟩ := hpair α hα
  exact ⟨x, hx, hx1, hM x hxM, p, hp, hM _ hp1, hM _ hp2⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
