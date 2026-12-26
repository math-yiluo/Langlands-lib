import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.Endoscopy.Data.TorusSplitting
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.RegularToralSemisimpleProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.Ngo.ToralTangentProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Regular points of the Lie algebra of a rational maximal torus -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.RegularCartan

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.Weighted.GeometricLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie

universe u

set_option backward.isDefEq.respectTransparency false

section Pinning

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance baseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable (K) in
/-- The Galois pinning datum over a separable closure whose torus is a given rational
maximal torus. -/
def pinning [IsSepClosure F K] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t) :
    GaloisPinningData F K G := by
  let r := hG.baseChange_fieldPoint (algebraBaseMap F K)
  let : Smooth G.X.hom := hG.smooth
  let hiK := (maximalTorusBaseChange F K G S t ht.1 ht.2.1).1 ht
  let hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S ht.1
  let rd := rootDatumExistence K _ r _ hs _ hiK
  let J := rd.choose
  let : Finite J := rd.choose_spec.choose
  let P := rd.choose_spec.choose_spec.choose
  let hP := rd.choose_spec.choose_spec.choose_spec
  let : P.IsReduced := hP.2
  let b := Langlands.LinearAlgebra.RootDatumBase.base P
  exact
    { torus := S
      inclusion := t
      isConnectedReductive := r
      isSplitTorus := hs
      isMaximalTorus := hiK
      rootIndex := J
      rootDatum := P
      isRootDatum := hP.1
      isReduced := hP.2
      base := b
      pinning := RootPinning.ofSplitMaximalTorus r hs _ hiK P hP.1 b }

/-- In characteristic zero the order of the Weyl group is a unit of the extension. -/
theorem weyl_unit [CharZero F] (d : GaloisPinningData F K G) :
    IsUnit (Nat.card d.toSplitPinning.rootDatum.weylGroup : K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Finite d.toSplitPinning.rootDatum.weylGroup := finite_weylGroup _
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit

/-- A torus tangent vector with nonzero root values has a toral evaluation point with unit
root discriminant. -/
theorem exists_tangent_unit (d : GaloisPinningData F K G)
    {ξ : lieKernel d.toSplitPinning.torus.toGrp K}
    (hξ : ∀ i, (Lie.characterValue (d.toSplitPinning.rootDatum.root i) ξ.val :
      DualNumber K).snd ≠ 0) :
    ∃ x : toralAlgebra K (characterLattice d.toSplitPinning.torus) →ₐ[K] K,
      IsToralTangent ξ x ∧ IsUnit (x (rootDiscriminant K d.toSplitPinning.rootDatum).val) := by
  classical
  obtain ⟨e, he, _⟩ := toralTangent K d.toSplitPinning.torus d.toSplitPinning.isSplitTorus
  refine ⟨e K ξ, he K ξ, ?_⟩
  let := Fintype.ofFinite d.toSplitPinning.rootIndex
  rw [rootDiscriminant_val, map_prod]
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_).isUnit
  rw [he K ξ]
  exact hξ i

end Pinning

section Centralizer

variable {F : Type u} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- If the image of a rational torus tangent vector over a separable closure has all root
values nonzero, then the torus represents the centralizer of its image in the Lie algebra. -/
theorem centralizer_eq (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F)
    (hroot : ∀ i, (Lie.characterValue ((pinning K hG t ht).toSplitPinning.rootDatum.root i)
      ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
        (lieKernelMap S.toGrp (Algebra.ofId F K) v)).val : DualNumber K).snd ≠ 0) :
    (Lie.elementCentralizer G (Lie.targetMap t F v)).IsRepresentedBy t := by
  let P := pinning K hG t ht
  have : IsAffineHom S.toGrp.X.hom := ht.2.1.isAffineHom
  have : IsAffineHom P.torus.toGrp.X.hom := ht.2.1.isAffineHom
  let ξ := (Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
    (lieKernelMap S.toGrp (Algebra.ofId F K) v)
  obtain ⟨e, he, hu⟩ := exists_tangent_unit P hroot
  have hfull := full_of_pinning P (weylUnitCentralizer _ P.toSplitPinning) (weyl_unit P) ξ e he hu
  let x : Space G := Additive.ofMul (Lie.targetMap t F v)
  have hv : GroupScheme.adjoint G K 1 (extend K G x).val =
      Additive.ofMul (Lie.targetMap t K (Lie.kernelBaseChangeEquiv F K S.toGrp K ξ)) := by
    rw [map_one]
    change Additive.ofMul (lieKernelMap G (Algebra.ofId F K) (Lie.targetMap t F v)) = _
    rw [MulEquiv.apply_symm_apply, lieKernelMap_target]
  have hfull' : FullToralCentralizer K t (GroupScheme.adjoint G K 1 (extend K G x).val).toMul := by
    rw [hv]
    exact hfull
  obtain ⟨T', j', hj', hZ⟩ := (toralConjugation G S t x 1 P.isMaximalTorus hfull').1
  have hle : SubgroupFunctor.range t ≤ Lie.elementCentralizer G x.toMul :=
    Lie.range_le_elementCentralizer_target t v
  let q := hZ.factorHom t hle
  have hq : q ≫ j' = t := hZ.factorHom_comp _ _
  have hqm : IsMaximalTorus q := by
    apply IsMaximalTorus.of_comp hj'.2.1
    rwa [hq]
  have : IsIso q := hqm.isIso_of_torus hj'.1
  let : IsClosedImmersion t.hom.hom.left := ht.2.1
  refine ⟨Over.mono_of_mono_left _, ?_⟩
  calc
    SubgroupFunctor.range t = SubgroupFunctor.range ((asIso q).hom ≫ j') :=
      congrArg SubgroupFunctor.range hq.symm
    _ = SubgroupFunctor.range j' := SubgroupFunctor.range_iso_comp (asIso q) j'
    _ = Lie.elementCentralizer G x.toMul := hZ.2

omit [CharZero F] [LocallyOfFiniteType G.X.hom] in
/-- Under the same root condition the image of the tangent vector is a regular toral
element of the Lie algebra. -/
theorem isRegularToral (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F)
    (hroot : ∀ i, (Lie.characterValue ((pinning K hG t ht).toSplitPinning.rootDatum.root i)
      ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
        (lieKernelMap S.toGrp (Algebra.ofId F K) v)).val : DualNumber K).snd ≠ 0) :
    IsRegularToral G (Additive.ofMul (Lie.targetMap t F v) : Space G) := by
  let P := pinning K hG t ht
  have : IsAffineHom S.toGrp.X.hom := ht.2.1.isAffineHom
  have : IsAffineHom P.torus.toGrp.X.hom := ht.2.1.isAffineHom
  let ξ := (Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
    (lieKernelMap S.toGrp (Algebra.ofId F K) v)
  refine ⟨K, inferInstance, inferInstance, P.toSplitPinning, ξ, hroot, 1, ?_⟩
  rw [map_one]
  change Additive.ofMul (lieKernelMap G (Algebra.ofId F K) (Lie.targetMap t F v)) =
    Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
      (Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap F K)).map P.inclusion) K ξ))
  rw [Lie.kernelBaseChangeEquiv_target P.inclusion ξ]
  change _ = Additive.ofMul (Lie.targetMap t K (Lie.kernelBaseChangeEquiv F K S.toGrp K ξ))
  rw [MulEquiv.apply_symm_apply, lieKernelMap_target]

end Centralizer

section RootValues

set_option maxRecDepth 5000 in
open GroupScheme.Lie in
/-- If the centralizer of `X` is represented by `t`, the range of the differential of `t` is
the kernel of `ad X`. -/
theorem mem_range_iff_lie_eq_zero {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (X : Space H) {T : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.X.hom] (t : T ⟶ H)
    (he : (elementCentralizer H X.toMul).IsRepresentedBy t) (Y : Space H) :
    Y ∈ LinearMap.range (targetMapLinear t k) ↔ ⁅X, Y⁆ = 0 := by
  rw [← SubgroupFunctor.lie_eq_range _ k t he]
  change Y ∈ elementCentralizerLie H X.toMul ↔ ⁅X, Y⁆ = 0
  refine ⟨fun h => ?_, mem_elementCentralizerLie_of_lie_eq_zero H X Y⟩
  let c := finiteCoordinates H
  let e := c.equiv (.of (CommRingCat.of k) k)
  have h' := (mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp h
  change adjointDifferentialFamily c X (e Y) = 0 at h'
  have hbr : adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    adjointDifferentialLieHom_apply_bracket c X Y
  apply e.injective
  rw [← hbr, h']
  exact e.map_zero.symm

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- The pinned toral vector of the image of a rational torus tangent vector is the image of
its differential over the extension. -/
theorem toralVector_pinning (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F) :
    toralVector (pinning K hG t ht).toSplitPinning
        ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
          (lieKernelMap S.toGrp (Algebra.ofId F K) v)) =
      Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMap t F v)) := by
  let P := pinning K hG t ht
  have : IsAffineHom S.toGrp.X.hom := ht.2.1.isAffineHom
  have : IsAffineHom P.torus.toGrp.X.hom := ht.2.1.isAffineHom
  let ξ := (Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
    (lieKernelMap S.toGrp (Algebra.ofId F K) v)
  change Additive.ofMul (Lie.targetMap
      ((GroupScheme.baseChange (algebraBaseMap F K)).map P.inclusion) K ξ) =
    Additive.ofMul ((Lie.kernelBaseChangeEquiv F K G K).symm
      (lieKernelMap G (Algebra.ofId F K) (Lie.targetMap t F v)))
  apply congrArg Additive.ofMul
  apply (Lie.kernelBaseChangeEquiv F K G K).injective
  rw [MulEquiv.apply_symm_apply, Lie.kernelBaseChangeEquiv_target P.inclusion ξ]
  change Lie.targetMap t K (Lie.kernelBaseChangeEquiv F K S.toGrp K ξ) = _
  rw [MulEquiv.apply_symm_apply, lieKernelMap_target]

/-- The pinned torus over the extension represents the centralizer of the extended vector. -/
theorem centralizer_pinning (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F)
    (hZ : (Lie.elementCentralizer G (Lie.targetMap t F v)).IsRepresentedBy t) :
    (Lie.elementCentralizer ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)
      (Lie.kernelFieldExtension (K := K) G (Lie.targetMap t F v))).IsRepresentedBy
        (pinning K hG t ht).toSplitPinning.inclusion := by
  rw [Lie.elementCentralizer_fieldBaseChange]
  exact SubgroupFunctor.IsRepresentedBy.baseChange (algebraBaseMap F K) hZ

/-- If a rational maximal torus represents the centralizer of the image of a torus tangent
vector, then every root takes a nonzero value on that vector over a separable closure. -/
theorem rootValue_ne_zero (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F)
    (hZ : (Lie.elementCentralizer G (Lie.targetMap t F v)).IsRepresentedBy t) :
    ∀ i, (Lie.characterValue ((pinning K hG t ht).toSplitPinning.rootDatum.root i)
      ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
        (lieKernelMap S.toGrp (Algebra.ofId F K) v)).val : DualNumber K).snd ≠ 0 := by
  intro i hi
  let p := (pinning K hG t ht).toSplitPinning
  have : LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have : IsAffineHom p.torus.toGrp.X.hom := p.isMaximalTorus.2.1.isAffineHom
  let ξ := (Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
    (lieKernelMap S.toGrp (Algebra.ofId F K) v)
  have hα : p.rootDatum.root i ∈ roots p.inclusion := by
    have h := (pinning K hG t ht).isRootDatum.2.1
    change Set.range p.rootDatum.root = roots p.inclusion at h
    rw [← h]
    exact ⟨i, rfl⟩
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hbr : ⁅toralVector p ξ, w⁆ = 0 := by
    rw [PinnedOrbit.toral_bracket ξ hw]
    change (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber K).snd • w = 0
    rw [hi, zero_smul]
  have hZK : (Lie.elementCentralizer _ (toralVector p ξ).toMul).IsRepresentedBy p.inclusion := by
    rw [toralVector_pinning K hG t ht v]
    exact centralizer_pinning K hG t ht v hZ
  obtain ⟨y, rfl⟩ := (mem_range_iff_lie_eq_zero (toralVector p ξ) p.inclusion hZK w).2 hbr
  have h0 : Lie.targetMapLinear p.inclusion K y ∈ weightSpace p.inclusion 0 :=
    Lie.targetMap_mem_weightSpace_zero _ y.toMul
  classical
  have hind := DirectSum.IsInternal.submodule_iSupIndep
    (isInternal_weightSpace_of_isSplitTorus K _ _ p.isSplitTorus p.inclusion)
  exact hw0 ((Submodule.disjoint_def.mp (hind.pairwiseDisjoint hα.1)) _ hw h0)

end RootValues

section Discriminant

/-- If `ad a` is killed by `X * N(X)` with `N(0) ≠ 0`, the determinant of `ad a` modulo its
kernel is nonzero. -/
theorem lieDiscriminant_ne_zero_of_aeval {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (a : L) (N : Polynomial F) (h0 : N.eval 0 ≠ 0)
    (h : LieAlgebra.ad F L a * Polynomial.aeval (LieAlgebra.ad F L a) N = 0) :
    lieDiscriminant F a ≠ 0 := by
  have hs := RegularToralSemisimpleProof.adKernelStable_of_aeval a N h0 h
  intro hdet
  rw [lieDiscriminant, LinearMap.det_eq_zero_iff_ker_ne_bot] at hdet
  apply hdet
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_ker] at hy
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  simp only [LieAlgebra.ad_apply] at hy ⊢
  exact hs w hy

end Discriminant

section Regular

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Under the root condition the image of the tangent vector has nonzero Lie discriminant. -/
theorem lieDiscriminant_ne_zero (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F)
    (hroot : ∀ i, (Lie.characterValue ((pinning K hG t ht).toSplitPinning.rootDatum.root i)
      ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
        (lieKernelMap S.toGrp (Algebra.ofId F K) v)).val : DualNumber K).snd ≠ 0) :
    lieDiscriminant F (Additive.ofMul (Lie.targetMap t F v) : Space G) ≠ 0 := by
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  obtain ⟨N, h0, hN⟩ := regularToralSemisimple G _ (isRegularToral K hG t ht v hroot)
  exact lieDiscriminant_ne_zero_of_aeval _ N h0 hN

end Regular

end Langlands.Endoscopy.LieKernel.RegularCartan
