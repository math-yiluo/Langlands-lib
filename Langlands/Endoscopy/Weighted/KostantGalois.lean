import Langlands.Ngo.KostantSection
import Langlands.Ngo.PrincipalTripleProof
import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.ToralTangentProof
import Langlands.GroupScheme.Reductive.StarFixedDominantDecomposition
import Langlands.GroupScheme.Lie.TangentGaloisTransport
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Rational.DynamicCocharacterTower
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.LinearAlgebra.RootDatumZeroFace
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # Galois transport for the pinned principal slice -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.KostantGalois

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local notation "b" => algebraBaseMap F K
local notation "MK" => Functor.obj (GroupScheme.baseChange b) M

local instance affineBaseChange : IsAffineHom (MK).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom b)
  infer_instance

variable (σ : K ≃ₐ[F] K)

/-- Transport of points in the split chart is coefficient change on the original group. -/
def point (g : Lie.AffinePoints MK K) : Lie.AffinePoints MK K :=
  (Lie.affineBaseChangeEquiv F K M K).symm
    (Lie.affineMap M σ.toAlgHom (Lie.affineBaseChangeEquiv F K M K g))

theorem adjoint_point (g : Lie.AffinePoints MK K) (x : Additive (lieKernel MK K)) :
    Lie.baseChangeGaloisEquiv F K M σ (adjoint MK K g x) =
      adjoint MK K (point σ g) (Lie.baseChangeGaloisEquiv F K M σ x) := by
  apply (Lie.kernelBaseChangeLinearEquiv F K M K).injective
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint, adjoint_naturality,
    Lie.kernelBaseChangeLinearEquiv_adjoint, Lie.baseChangeGaloisEquiv_apply,
    LinearEquiv.apply_symm_apply, point, MulEquiv.apply_symm_apply]

section Torus

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
local notation "TK" => Functor.obj (CommGroupScheme.baseChange b) T

/-- Coefficient transport of an infinitesimal torus point. -/
def tangent (ξ : lieKernel (TK).toGrp K) : lieKernel (TK).toGrp K :=
  (Lie.baseChangeGaloisEquiv F K T.toGrp σ (Additive.ofMul ξ)).toMul

theorem tangent_character (ξ : lieKernel (TK).toGrp K) (χ : characterLattice TK) :
    (Lie.characterValue (characterLattice.galoisRepresentation F K T σ χ)
      (tangent σ T ξ).val : DualNumber K).snd =
      σ (Lie.characterValue χ ξ.val : DualNumber K).snd := by
  let f : DualNumber K →ₐ[K] Lie.GaloisTestAlgebra σ (DualNumber K) := {
    toRingHom := (GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of F) σ.toAlgHom).toRingHom
    commutes' a := TrivSqZeroExt.ext rfl (map_zero σ) }
  have hp : Lie.galoisTestPoint F K σ (DualNumber K) T.toGrp (tangent σ T ξ).val =
      Lie.affineMap (TK).toGrp f ξ.val := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp (Lie.GaloisTestAlgebra σ (DualNumber K))).injective
    rw [Lie.affineBaseChangeEquiv_galoisTestPoint]
    refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality F K T.toGrp f ξ.val).symm
    let e := Lie.kernelBaseChangeLinearEquiv F K T.toGrp K
    have h : e (Additive.ofMul (tangent σ T ξ)) =
        lieKernelMapLinear T.toGrp σ.toAlgHom (e (Additive.ofMul ξ)) :=
      LinearEquiv.apply_symm_apply e _
    exact congrArg (fun y : Additive (lieKernel T.toGrp K) => y.toMul.val) h
  rw [Lie.characterValue_galoisRepresentation, hp, CocharacterDatum.characterValue_affineMap]
  rfl

end Torus

variable (P : GaloisPinningData F K M)
local notation "p" => GaloisPinningData.toSplitPinning P

section Toral
variable [IsAffineHom P.torus.toGrp.X.hom]

private theorem target_transport {N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom N.X.hom] (i : N ⟶ M)
    (x : Additive (lieKernel ((GroupScheme.baseChange b).obj N) K)) :
    Lie.baseChangeGaloisEquiv F K M σ
        (Lie.targetMapLinear ((GroupScheme.baseChange b).map i) K x) =
      Lie.targetMapLinear ((GroupScheme.baseChange b).map i) K
        (Lie.baseChangeGaloisEquiv F K N σ x) := by
  apply (Lie.kernelBaseChangeLinearEquiv F K M K).injective
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_target, Lie.kernelBaseChangeLinearEquiv_target,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
  exact congrArg Additive.ofMul (lieKernelMap_target i σ.toAlgHom
    (Lie.kernelBaseChangeLinearEquiv F K N K x).toMul)

theorem toralVector_tangent (ξ : lieKernel (p).torus.toGrp K) :
    Lie.baseChangeGaloisEquiv F K M σ (toralVector p ξ) =
      toralVector p (tangent σ P.torus ξ) := by
  have h := target_transport σ P.inclusion (Additive.ofMul ξ)
  exact h

end Toral

variable [LocallyOfFiniteType M.X.hom]

/-- The ordinary action preserves the base and carries each pinned vector to the
pinned vector at the corresponding simple root. -/
structure PreservesPinning : Prop where
  based : P.galoisAction σ ∈ (p).basedRootDatumAut
  simple (a : (p).base.support) :
    Lie.baseChangeGaloisEquiv F K M σ ((p).pinning.rootVector a) =
      (p).pinning.rootVector ⟨(P.galoisAction σ).indexEquiv a, (based a).mp a.property⟩

variable (h : PreservesPinning σ P)
include h

theorem plus_fixed : Lie.baseChangeGaloisEquiv F K M σ (principalPlus p) = principalPlus p := by
  let e := (P.galoisAction σ).indexEquiv.subtypeEquiv (fun a => h.based a)
  unfold principalPlus
  let f := (Lie.baseChangeGaloisEquiv F K M σ).toAddEquiv
  exact (map_sum f _ _).trans (Fintype.sum_equiv e _ _ h.simple)

theorem principal_pairing (χ : characterLattice (p).torus) :
    latticePairing (p).torus ((P.galoisAction σ).weightEquiv χ) (principalCocharacter p) =
      latticePairing (p).torus χ (principalCocharacter p) := by
  let θ := P.galoisAction σ
  rw [← (p).isRootDatum.1]
  unfold principalCocharacter
  simp only [map_sum]
  apply Eq.symm
  apply Finset.sum_equiv θ.indexEquiv (fun _ => by simp)
  intro i _
  have hi := LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based (p).base θ h.based i
  rw [RootPairing.Base.isPos_iff, RootPairing.Base.isPos_iff] at hi
  simp only [hi]
  split
  · exact (P.pairing_weightEquiv_coroot θ χ i).symm
  · simp

variable [IsAffineHom P.torus.toGrp.X.hom]

theorem h_fixed : Lie.baseChangeGaloisEquiv F K M σ (principalH p) = principalH p := by
  let ν := principalCocharacter p
  have hH : principalH p = toralVector p (Lie.cocharacterTangent ν) := by
    unfold principalH Lie.cocharacterLieVector
    rw [Lie.targetMap_comp_apply]
    rfl
  rw [hH, toralVector_tangent]
  apply congrArg (toralVector p)
  obtain ⟨e, he, -⟩ := toralTangent K (p).torus (p).isSplitTorus
  apply (e K).injective
  apply toralAlgHom_ext K
  intro χ
  obtain ⟨ψ, rfl⟩ := (P.galoisAction σ).weightEquiv.surjective χ
  rw [he K, (he K _).cocharacter, principal_pairing σ P h]
  have ht := tangent_character σ P.torus (Lie.cocharacterTangent ν) ψ
  rw [Lie.characterValue_cocharacterTangent_snd, map_intCast] at ht
  exact ht

theorem minus_fixed (hc : GoodCharacteristic K (p).base) :
    Lie.baseChangeGaloisEquiv F K M σ (principalMinus p) = principalMinus p := by
  let f := Lie.baseChangeGaloisEquiv F K M σ
  have ht := (principalTriple K MK p hc).2
  obtain ⟨htor, hder, hp, hm, hbr, hnil⟩ :=
    (ht (principalH p) (principalMinus p)).mpr ⟨rfl, rfl⟩
  refine ((ht (principalH p) (f (principalMinus p))).mp ?_).2
  refine ⟨htor, hder, hp, ?_, ?_, ?_⟩
  · rw [neg_smul, two_smul] at hm ⊢
    have he := congrArg f hm
    have hf : f (-(principalMinus p + principalMinus p)) =
        -(f (principalMinus p) + f (principalMinus p)) :=
      (map_neg f.toAddEquiv _).trans (congrArg Neg.neg (map_add f.toAddEquiv _ _))
    rw [hf] at he
    dsimp [f] at he
    rw [Lie.baseChangeGaloisEquiv_lie F K σ M, h_fixed σ P h] at he
    exact he
  · have he := congrArg f hbr
    dsimp [f] at he
    rw [Lie.baseChangeGaloisEquiv_lie F K σ M, h_fixed σ P h, plus_fixed σ P h] at he
    exact he
  · intro h0
    rw [hnil h0]
    exact map_zero f.toAddEquiv

omit h [LocallyOfFiniteType M.X.hom] [IsAffineHom P.torus.toGrp.X.hom] in
private theorem slice_iff (x : Additive (lieKernel MK K)) :
    InKostantSlice p x ↔ ⁅principalPlus p, x - principalMinus p⁆ = 0 := by
  have hid : (fun y : Additive (lieKernel MK K) =>
      lieKernelMapLinear MK (Algebra.ofId K K) y) = id :=
    funext fun _ => Lie.kernelCoefficientMap_id _ _
  unfold InKostantSlice
  rw [show ⇑(lieKernelMapLinear MK (Algebra.ofId K K)) = id from hid,
    id_eq, Set.image_id, Submodule.span_eq, principalCentralizer, LinearMap.mem_ker, LieAlgebra.ad_apply]

/-- The slice is stable under ordinary Galois transport, including in semisimple rank zero. -/
theorem slice (hc : GoodCharacteristic K (p).base) {x : Additive (lieKernel MK K)}
    (hx : InKostantSlice p x) : InKostantSlice p (Lie.baseChangeGaloisEquiv F K M σ x) := by
  rw [slice_iff] at hx ⊢
  let f := Lie.baseChangeGaloisEquiv F K M σ
  have hz : f 0 = 0 := map_zero f.toAddEquiv
  have hs : f (x - principalMinus p) = f x - f (principalMinus p) := map_sub f.toAddEquiv _ _
  have he := (congrArg f hx).trans hz
  dsimp [f] at he hs
  rw [Lie.baseChangeGaloisEquiv_lie F K σ M, plus_fixed σ P h, hs, minus_fixed σ P h hc] at he
  exact he

omit h [LocallyOfFiniteType M.X.hom] [IsAffineHom P.torus.toGrp.X.hom] [IsAffineHom M.X.hom] in
theorem point_mem {U : SubgroupFunctor MK} {g : Lie.AffinePoints MK K}
    (hg : g ∈ U.carrier _) :
    point σ g ∈ (SubgroupFunctor.galoisTransport F K M σ U).carrier _ := by
  let f : K →ₐ[K] Lie.GaloisTestAlgebra σ K := {
    toRingHom := σ.toRingEquiv.toRingHom
    commutes' _ := rfl }
  let θ := Lie.galoisTestIso F K σ K
  have hp : Lie.galoisTestPoint F K σ K M (point σ g) = Lie.affineMap MK f g := by
    apply (Lie.affineBaseChangeEquiv F K M (Lie.GaloisTestAlgebra σ K)).injective
    rw [Lie.affineBaseChangeEquiv_galoisTestPoint, point, MulEquiv.apply_symm_apply,
      Lie.affineBaseChangeEquiv_naturality]
    rfl
  change point σ g ∈ (SubgroupFunctor.descentTransport b _ _ M U).carrier _
  rw [SubgroupFunctor.mem_descentTransport_iff_descentPoint]
  have h₁ := U.comp_mem ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op) hg
  change Lie.affineMap MK f g ∈ _ at h₁
  rw [← hp] at h₁
  have h₂ := U.comp_mem θ.hom h₁
  change θ.hom ≫ (θ.inv ≫ _) ∈ _ at h₂
  simpa only [Iso.hom_inv_id_assoc] using h₂

omit h [IsAffineHom P.torus.toGrp.X.hom] in
private theorem unipotent (ν : cocharacterLattice (p).torus)
    (hν : ∀ i, 0 < latticePairing (p).torus ((p).rootDatum.root i) ν ↔
      0 < latticePairing (p).torus ((p).rootDatum.root ((P.galoisAction σ).indexEquiv i)) ν) :
    SubgroupFunctor.galoisTransport F K M σ
        (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ (p).inclusion)) =
      Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ (p).inclusion) := by
  let θ := P.galoisAction σ
  let nuG := cocharacterLattice.galoisRepresentation F K P.torus σ ν
  refine (unipotent_galoisRepresentation P.inclusion σ ν).symm.trans ?_
  have hsign (α : characterLattice (p).torus) (hα : α ∈ relativeRoots (p).inclusion) :
      0 < latticePairing (p).torus α nuG ↔ 0 < latticePairing (p).torus α ν := by
    obtain ⟨a, rfl⟩ : ∃ a, (p).rootDatum.root a = α := by
      rw [← Set.mem_range, (p).isRootDatum.2.1]
      exact hα
    obtain ⟨i, rfl⟩ := θ.indexEquiv.surjective a
    have he : latticePairing (p).torus ((p).rootDatum.root (θ.indexEquiv i)) nuG =
        latticePairing (p).torus ((p).rootDatum.root i) ν := by
      rw [← θ.root_weightMap_apply (p).rootDatum (p).rootDatum i]
      exact latticePairing_galoisRepresentation F K P.torus σ _ _
    rw [he]
    exact hν i
  have hinc := relativeRootSignInclusions K MK (p).isConnectedReductive (p).torus (p).inclusion
    ((p).isMaximalTorus.isMaximalSplitTorus (p).isSplitTorus)
  apply le_antisymm
  · exact (hinc nuG ν).2 fun α hα => (hsign α hα).mp
  · exact (hinc ν nuG).2 fun α hα => (hsign α hα).mpr

omit [IsAffineHom P.torus.toGrp.X.hom] in
theorem positive : SubgroupFunctor.galoisTransport F K M σ (Dynamic.unipotent (p).positiveGm) =
    Dynamic.unipotent (p).positiveGm := by
  apply unipotent σ P (p).positiveCocharacter
  intro i
  rw [(p).latticePairing_root_positiveCocharacter_pos_iff,
    (p).latticePairing_root_positiveCocharacter_pos_iff]
  exact (LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
    (p).base (P.galoisAction σ) h.based i).symm

omit [IsAffineHom P.torus.toGrp.X.hom] in
theorem negative : SubgroupFunctor.galoisTransport F K M σ
      (Dynamic.unipotent (Dynamic.oppositeCocharacter (p).positiveGm)) =
    Dynamic.unipotent (Dynamic.oppositeCocharacter (p).positiveGm) := by
  unfold SplitPinning.positiveGm
  rw [← groupHom_neg_comp_eq_oppositeCocharacter]
  apply unipotent σ P (-(p).positiveCocharacter)
  intro i
  have hi := LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
    (p).base (P.galoisAction σ) h.based i
  rw [← (p).latticePairing_root_positiveCocharacter_pos_iff,
      ← (p).latticePairing_root_positiveCocharacter_pos_iff] at hi
  have h₁ := (p).latticePairing_root_positiveCocharacter_ne_zero i
  have h₂ := (p).latticePairing_root_positiveCocharacter_ne_zero ((P.galoisAction σ).indexEquiv i)
  rw [map_neg, map_neg]
  omega

end Langlands.Endoscopy.Weighted.KostantGalois
