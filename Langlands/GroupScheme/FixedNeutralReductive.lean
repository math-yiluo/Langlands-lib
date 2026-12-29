import Langlands.GroupScheme.FixedLieKilling
import Langlands.GroupScheme.KillingPositiveIndexTransport
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.ElementCentralizerNonunipotent
import Langlands.GroupScheme.Lie.QuotientConnectedKernelDimension
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.SubgroupLieIdeal
import Langlands.GroupScheme.Reductive.AlgebraicallyClosedPseudoReductive
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof

/-! # Reductivity of the neutral fixed subgroup for an automorphism stabilizing a maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

open Langlands.GroupScheme.Lie LieAlgebra

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "L" => Additive (lieKernel G k)

namespace FixedLieKilling

/-- The adjoint action of a tangent vector from a unipotent subgroup is nilpotent. -/
theorem nilpotent_ad {U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom]
    (i : U ⟶ G) (hu : IsUnipotent U) (X : Additive (lieKernel U k)) :
    IsNilpotent (ad k L (targetMapLinear i k X)) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let c := finiteCoordinates G
  let e := coordinateEquiv c k
  let E := e.conjAlgEquiv k
  let M : Matrix (Fin (Module.finrank k L)) (Fin (Module.finrank k L)) k ≃ₐ[k]
      Module.End k (Fin (Module.finrank k L) → k) := Matrix.toLinAlgEquiv'
  have h : E (ad k L (targetMapLinear i k X)) =
      M ((adjointRepresentation c).tangentMatrix k (targetMap i k X.toMul)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨Y, rfl⟩ := e.surjective v
    rw [LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_apply_apply, ad_apply]
    exact (adjointKernelDifferential_mulVec c k (targetMapLinear i k X) Y).symm
  rw [← IsNilpotent.map_iff (f := E) E.injective, h, IsNilpotent.map_iff M.injective,
    ← MatrixRepresentation.tangentMatrix_restrict]
  exact ((adjointRepresentation c).restrict i).isNilpotent_tangentMatrix_of_isUnipotent hu k X.toMul

omit [LocallyOfFiniteType G.X.hom] in
/-- The derivative of an automorphism stabilizing a torus carries each root space to a
root space, with character transported through the induced torus isomorphism. -/
theorem maps_root_spaces (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (a : G ≅ G)
    (ha : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (r : characterLattice T) (hr : r ∈ roots i) (x : L) (hx : x ∈ weightSpace i r) :
    ∃ s ∈ roots i, lieKernelLieEquivOfIso a k x ∈ weightSpace i s := by
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have h₁ : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have h₂ : (SubgroupFunctor.range i).IsRepresentedBy (i ≫ a.hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, ha⟩
  let t : T.toGrp ≅ T.toGrp := h₁.isoOfIsRepresentedBy h₂
  have ht : t.inv ≫ i = i ≫ a.hom := by
    exact (congrArg (t.inv ≫ ·) (h₁.isoOfIsRepresentedBy_hom_comp h₂).symm).trans
      (t.inv_hom_id_assoc _)
  refine ⟨characterLattice.comapIso t r, ⟨(map_ne_zero_iff _ (characterLattice.comapIso t).injective).mpr hr.1, ?_⟩, ?_⟩
  · rw [weightSpace_comapIso, ht]
    intro hbot
    apply hr.2
    apply eq_bot_iff.mpr
    intro y hy
    have h := lieKernelHomLinear_mem_weightSpace a.hom i r hy
    rw [hbot, Submodule.mem_bot] at h
    exact (lieKernelLieEquivOfIso a k).injective (h.trans (map_zero (lieKernelLieEquivOfIso a k)).symm)
  · rw [weightSpace_comapIso, ht]
    exact lieKernelHomLinear_mem_weightSpace a.hom i r hx

open SplitKillingForm in
/-- A fixed tangent vector orthogonal to the fixed Lie algebra is toral. -/
theorem semisimple_of_orthogonal [CharZero k] (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (a : G ≅ G)
    (ha : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (x : L) (hx : lieKernelLieEquivOfIso a k x = x)
    (horth : ∀ y, lieKernelLieEquivOfIso a k y = y → killingForm k L x y = 0) :
    IsSemisimpleElement G x.toMul := by
  classical
  obtain ⟨J, hJ, P, hP, _⟩ := rootDatumExistenceIndependent k G hG T hT i hi
  let : Fintype J := Fintype.ofFinite J
  have hx0 : x ∈ weightSpace i 0 := by
    refine mem_zero_of_orthogonal (isInternal_weightSpace_of_isSplitTorus k G T hT i)
      (fun hu hv => lie_mem_weightSpace_add i hu hv) (roots i) (hT.finite_relativeRoots i)
      (fun _ h h' => ⟨h, h'⟩) ?_ ?_ _ (maps_root_spaces i hi a ha) hx horth
    · intro r hr
      rw [← hP.2.1] at hr
      obtain ⟨j, rfl⟩ := hr
      exact finrank_weightSpace_root hG hT i hi P hP j
    · intro r hr
      rw [← hP.2.1] at hr
      obtain ⟨j, rfl⟩ := hr
      obtain ⟨u, hu, v, hv, huv⟩ := exists_rootPair hG hT i hi P hP j
      refine ⟨?_, u, hu, v, hv, ?_⟩
      · rw [← hP.2.1]
        exact ⟨P.reflectionPerm j j, by rw [P.root_reflectionPerm, P.reflection_apply_self]⟩
      · have hpos : 0 < P.CorootForm (P.coroot j) (P.coroot j) := by
          rw [P.corootForm_apply_apply]
          exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, by simp⟩
        have hn : ((P.CorootForm (P.coroot j) (P.coroot j) : ℤ) : k) ≠ 0 :=
          Int.cast_ne_zero.mpr hpos.ne'
        intro h
        apply hn
        rw [← killingForm_corootVector_self hG hT i hi P hP j,
          killingForm_corootVector_eq_two_mul hP hv huv, h, mul_zero]
  have : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have ht := AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule hG hT i hi le_rfl hx0
  rw [RelativeRoot.tangentSubmodule_range] at ht
  obtain ⟨ξ, rfl⟩ := ht
  intro n ρ
  change IsGeometricallySemisimpleMatrix (ρ.tangentMatrix k (targetMap i k ξ.toMul))
  rw [← MatrixRepresentation.tangentMatrix_restrict]
  exact isSemisimpleElement_of_isSplitTorus hT ξ.toMul n (ρ.restrict i)

/-- A tangent vector from a normal unipotent subgroup is orthogonal to the whole
subgroup for the Killing form of the ambient group. -/
theorem orthogonal_of_normal_unipotent {H U : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom]
    (j : H ⟶ G) (i : U ⟶ H) (hi : IsClosedSubgroup i)
    (hu : IsUnipotent U) (hn : (SubgroupFunctor.range i).IsNormal)
    (X : Additive (lieKernel U k)) (Y : Additive (lieKernel H k)) :
    killingForm k L (targetMapLinear (i ≫ j) k X) (targetMapLinear j k Y) = 0 := by
  let I := (targetMapLieHom (i ≫ j) k).range
  refine killing_eq_zero_of_normalizes I ?_ ⟨X, rfl⟩ ?_
  · rintro _ ⟨z, rfl⟩
    exact nilpotent_ad (i ≫ j) hu z
  · rintro _ ⟨z, rfl⟩
    let F := SubgroupFunctor.range i
    have hrep : F.IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
    have hZ : targetMapLinear i k z ∈ F.lie k := by
      rw [F.lie_eq_range k i hrep]
      exact ⟨z, rfl⟩
    have hb : ⁅Y, targetMapLinear i k z⁆ ∈ F.lie k :=
      F.lie_lie_mem_of_isNormal hn i hrep Y hZ
    rw [F.lie_eq_range k i hrep] at hb
    obtain ⟨w, hw⟩ := hb
    refine ⟨w, ?_⟩
    change targetMapLinear j k (targetMapLinear i k w) =
      ⁅targetMapLinear j k Y, targetMapLinear j k (targetMapLinear i k z)⁆
    rw [hw, targetMapLinear_lie]

omit [LocallyOfFiniteType G.X.hom] in
/-- The tangent space of the identity component of the fixed subgroup is the fixed
space of the derivative, because dual-number points at the identity lift to the open
identity component. -/
theorem fixed_iff {C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom C.X.hom] [Smooth C.X.hom] (a : G ≅ G) (j : C ⟶ G)
    (hrep : (endomorphismFixedSubgroup a.hom).IsRepresentedBy j) (x : L) :
    lieKernelLieEquivOfIso a k x = x ↔
      ∃ z : Additive (lieKernel (identityComponent C) k),
        targetMapLinear (identityComponentι C ≫ j) k z = x := by
  have hfix : lieKernelLieEquivOfIso a k x = x ↔
      x ∈ (endomorphismFixedSubgroup a.hom).lie k := by
    constructor
    · intro h
      exact congrArg (fun z : L => z.toMul.val) h
    · intro h
      exact Additive.toMul.injective (Subtype.ext h)
  rw [hfix, SubgroupFunctor.lie_eq_range _ k j hrep]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Additive.ofMul (smoothKernelLift (identityComponentι C) k inferInstance z.toMul), ?_⟩
    exact congrArg (fun y => Additive.ofMul (targetMap j k y))
      (targetMap_smoothKernelLift (identityComponentι C) k inferInstance z.toMul)
  · rintro ⟨z, rfl⟩
    exact ⟨targetMapLinear (identityComponentι C) k z, rfl⟩

end FixedLieKilling

open FixedLieKilling in
/-- Over an algebraically closed field of characteristic zero, if an automorphism
preserves a maximal torus, the identity component of its smooth fixed group is reductive. -/
theorem fixedNeutralReductive [IsAlgClosed k] [CharZero k] (hG : IsConnectedReductive G)
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t) (a : G ≅ G)
    (ha : SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t)
    {C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom C.X.hom] [Smooth C.X.hom]
    (j : C ⟶ G) (hrep : (endomorphismFixedSubgroup a.hom).IsRepresentedBy j) :
    IsConnectedReductive (identityComponent C) := by
  apply IsPseudoReductive.isConnectedReductive_of_isAlgClosed
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro U i hi hs hc hu hn
  have : IsAffineHom U.X.hom := IsClosedSubgroup.isAffineHom hi
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono j.hom.hom := hrep.1
  have : Mono (identityComponentι C).hom.hom := Over.mono_of_mono_left _
  let l := identityComponentι C ≫ j
  have : Mono (i ≫ l).hom.hom := by simp only [l, Grp.comp_hom_hom]; infer_instance
  by_contra hne
  obtain ⟨X, hX⟩ := exists_tangent_ne_zero_of_range_ne_bot i hne
  have hfix : lieKernelLieEquivOfIso a k (targetMapLinear (i ≫ l) k X) =
      targetMapLinear (i ≫ l) k X := (fixed_iff a j hrep _).mpr ⟨targetMapLinear i k X, rfl⟩
  have hss := semisimple_of_orthogonal hG ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
    t ht a ha _ hfix (by
      intro y hy
      obtain ⟨Y, rfl⟩ := (fixed_iff a j hrep y).mp hy
      exact orthogonal_of_normal_unipotent l i hi hu hn X Y)
  apply hX
  apply targetMapLinear_injective (i ≫ l) k
  rw [map_zero]
  exact Additive.toMul.injective (targetMap_eq_one_of_isUnipotent (i ≫ l) hu X.toMul hss)

end Langlands.GroupScheme
