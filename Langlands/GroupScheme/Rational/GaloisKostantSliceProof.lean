import Langlands.GroupScheme.Rational.GaloisKostantSlice
import Langlands.GroupScheme.Rational.ChevalleyRootHeights
import Langlands.GroupScheme.Rational.CompatiblePinningRestriction
import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Proof of Galois stability of the Kostant slice of a Galois-compatible pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.Ngo
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 12000

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

local notation "b" => algebraBaseMap k K

/-- The base change to `K` of an affine group scheme over `k` is affine. -/
local instance galoisKostantSliceProofBaseAffine {N : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom N.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj N).X.hom := by
  change IsAffineHom (Limits.pullback.snd N.X.hom b)
  infer_instance

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

variable (D : GaloisCompatiblePinningData k K G)

local notation "T_K" =>
  CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) D.torus
local notation "j_K" =>
  CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) D.inclusion

/-- The group isomorphism underlying the torus identification of the data. -/
private def torusGroupIso : D.pinning.torus.toGrp ≅ (T_K).toGrp where
  hom := CommGroupScheme.groupHom D.torusIso.hom
  inv := CommGroupScheme.groupHom D.torusIso.inv
  hom_inv_id := congrArg Additive.toMul D.torusIso.hom_inv_id
  inv_hom_id := congrArg Additive.toMul D.torusIso.inv_hom_id

/-- The base change of the descended torus is split. -/
theorem baseChange_torus_isSplitTorus : IsSplitTorus (T_K).toGrp :=
  IsSplitTorus.of_iso (torusGroupIso D).symm D.pinning.isSplitTorus

/-- The group is locally of finite type over `k`: its base change to `K` is smooth, and local
finite type descends along the fpqc morphism `Spec K ⟶ Spec k`. -/
theorem locallyOfFiniteType (D : GaloisCompatiblePinningData k K G) :
    LocallyOfFiniteType G.X.hom := by
  have hs := D.pinning.isConnectedReductive.smooth
  have hK : LocallyOfFiniteType (Limits.pullback.snd G.X.hom b) := by
    change LocallyOfFiniteType (G_K).X.hom
    infer_instance
  obtain ⟨h1, h2, h3⟩ := fieldExtension_fpqc k K
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @LocallyOfFiniteType) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := G.X.hom) (g := b) ⟨⟨h1, h2⟩, h3⟩ hK

/-- The descended torus is affine over `k`: its base change to `K` is a split torus, and
affineness descends along the fpqc morphism `Spec K ⟶ Spec k`. -/
theorem isAffineHom_torus (D : GaloisCompatiblePinningData k K G) :
    IsAffineHom D.torus.toGrp.X.hom := by
  have hK : IsAffineHom (Limits.pullback.snd D.torus.toGrp.X.hom b) :=
    (baseChange_torus_isSplitTorus D).isAffineHom
  obtain ⟨h1, h2, h3⟩ := fieldExtension_fpqc k K
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := D.torus.toGrp.X.hom) (g := b) ⟨⟨h1, h2⟩, h3⟩ hK

/-- The Galois map fixes the sum of the pinned simple-root vectors. -/
theorem baseChangeGaloisEquiv_principalPlus (σ : K ≃ₐ[k] K) :
    Lie.baseChangeGaloisEquiv k K G σ (principalPlus D.pinning) = principalPlus D.pinning := by
  unfold principalPlus
  let f := (Lie.baseChangeGaloisEquiv k K G σ).toAddEquiv
  exact (map_sum f _ _).trans
    (Fintype.sum_equiv (D.action σ) _ _ fun a => D.rootVectors_compatible σ a)

section Coroots

private theorem baseChange_inclusion_isClosed : IsClosedSubgroup j_K := by
  have h : j_K = CommGroupScheme.groupHom D.torusIso.inv ≫ D.pinning.inclusion := by
    rw [D.inclusion_eq]
    change _ = CommGroupScheme.groupHom (D.torusIso.inv ≫ D.torusIso.hom) ≫ _
    rw [D.torusIso.inv_hom_id]
    exact (Category.id_comp _).symm
  rw [h]
  exact D.pinning.isMaximalTorus.2.1.iso_comp (torusGroupIso D).symm

private local instance baseChange_inclusion_mono : Mono (j_K).hom.hom.left := by
  have : IsClosedImmersion (j_K).hom.hom.left := baseChange_inclusion_isClosed D
  infer_instance

/-- The Galois permutation of the roots transports every coroot. -/
theorem congr_coroot_rootIndexAction (σ : K ≃ₐ[k] K) (α : D.pinning.rootIndex) :
    cocharacterLattice.congr D.torusIso (D.pinning.rootDatum.coroot (D.rootIndexAction σ α)) =
      cocharacterLattice.galoisRepresentation k K D.torus σ
        (cocharacterLattice.congr D.torusIso (D.pinning.rootDatum.coroot α)) := by
  have := D.pinning.isConnectedReductive.smooth
  have : Finite (weylImage (T := T_K) j_K) :=
    splitTorusWeylImageFinite K _ _ (baseChange_torus_isSplitTorus D) _
      (baseChange_inclusion_isClosed D)
  have h := IsRootDatumOf.galoisRootIndexEquiv_coroot k K D.inclusion
    D.transportedRootDatum_isRootDatum σ α
  simp only [transportedRootDatum, torusTransportRootDatum_coroot] at h
  exact h

end Coroots

/-- The Galois action on cocharacters of the descended torus fixes the sum of the positive
coroots. -/
theorem galoisRepresentation_principalCocharacter (σ : K ≃ₐ[k] K) :
    cocharacterLattice.galoisRepresentation k K D.torus σ
        (cocharacterLattice.congr D.torusIso (principalCocharacter D.pinning)) =
      cocharacterLattice.congr D.torusIso (principalCocharacter D.pinning) := by
  classical
  unfold principalCocharacter
  rw [map_sum, map_sum]
  apply Finset.sum_equiv (D.rootIndexAction σ) (fun _ => by simp)
  intro α _
  rw [D.height_rootIndexAction σ α]
  split_ifs
  · exact (D.congr_coroot_rootIndexAction σ α).symm
  · simp

section TorusAffine

variable [IsAffineHom D.torus.toGrp.X.hom]

/-- The Galois transport of the tangent vector of a cocharacter of the base-changed torus is the
tangent vector of the Galois-transported cocharacter. -/
theorem tangent_cocharacterTangent (σ : K ≃ₐ[k] K) (y : cocharacterLattice T_K) :
    Endoscopy.Weighted.KostantGalois.tangent σ D.torus (Lie.cocharacterTangent y) =
      Lie.cocharacterTangent (cocharacterLattice.galoisRepresentation k K D.torus σ y) := by
  obtain ⟨e, he, -⟩ := toralTangent K T_K (baseChange_torus_isSplitTorus D)
  apply (e K).injective
  apply toralAlgHom_ext K
  intro χ
  obtain ⟨ψ, rfl⟩ := (characterLattice.galoisEquiv k K D.torus σ).surjective χ
  change (e K _) (toralLinear K (characterLattice.galoisRepresentation k K D.torus σ ψ)) =
    (e K _) (toralLinear K (characterLattice.galoisRepresentation k K D.torus σ ψ))
  rw [he K, (he K _).cocharacter, latticePairing_galoisRepresentation,
    Endoscopy.Weighted.KostantGalois.tangent_character, Lie.characterValue_cocharacterTangent_snd,
    map_intCast]

/-- The Galois map commutes with the differential of the base change of the descended torus
inclusion. -/
theorem baseChangeGaloisEquiv_targetMap (σ : K ≃ₐ[k] K) (x : lieKernel (T_K).toGrp K) :
    Lie.baseChangeGaloisEquiv k K G σ (Additive.ofMul (Lie.targetMap j_K K x)) =
      Additive.ofMul
        (Lie.targetMap j_K K (Endoscopy.Weighted.KostantGalois.tangent σ D.torus x)) := by
  change Lie.baseChangeGaloisEquiv k K G σ
      (Lie.targetMapLinear j_K K (Additive.ofMul x)) =
    Lie.targetMapLinear j_K K (Lie.baseChangeGaloisEquiv k K D.torus.toGrp σ (Additive.ofMul x))
  apply (Lie.kernelBaseChangeLinearEquiv k K G K).injective
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_target, Lie.kernelBaseChangeLinearEquiv_target,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
  exact congrArg Additive.ofMul (lieKernelMap_target D.inclusion σ.toAlgHom
    (Lie.kernelBaseChangeLinearEquiv k K D.torus.toGrp K (Additive.ofMul x)).toMul)

omit [IsAffineHom D.torus.toGrp.X.hom] in
/-- The tangent of the sum of the positive coroots is the image of the tangent of the
transported cocharacter under the base change of the descended inclusion. -/
theorem principalH_eq_targetMap :
    principalH D.pinning = Additive.ofMul (Lie.targetMap j_K K
      (Lie.cocharacterTangent
        (cocharacterLattice.congr D.torusIso (principalCocharacter D.pinning)))) := by
  unfold principalH Lie.cocharacterLieVector Lie.cocharacterTangent
  rw [D.inclusion_eq]
  rfl

/-- The Galois map fixes the tangent of the sum of the positive coroots. -/
theorem baseChangeGaloisEquiv_principalH (σ : K ≃ₐ[k] K) :
    Lie.baseChangeGaloisEquiv k K G σ (principalH D.pinning) = principalH D.pinning := by
  rw [principalH_eq_targetMap, baseChangeGaloisEquiv_targetMap, tangent_cocharacterTangent,
    galoisRepresentation_principalCocharacter]

end TorusAffine

/-- In good characteristic the Galois map fixes the lowering vector of the principal triple. -/
theorem baseChangeGaloisEquiv_principalMinus (hc : GoodCharacteristic K D.pinning.base)
    (σ : K ≃ₐ[k] K) :
    Lie.baseChangeGaloisEquiv k K G σ (principalMinus D.pinning) = principalMinus D.pinning := by
  have := D.locallyOfFiniteType
  have := D.isAffineHom_torus
  let f := Lie.baseChangeGaloisEquiv k K G σ
  have ht := (principalTriple K G_K D.pinning hc).2
  obtain ⟨htor, hder, hp, hm, hbr, hnil⟩ :=
    (ht (principalH D.pinning) (principalMinus D.pinning)).mpr ⟨rfl, rfl⟩
  refine ((ht (principalH D.pinning) (f (principalMinus D.pinning))).mp ?_).2
  refine ⟨htor, hder, hp, ?_, ?_, ?_⟩
  · rw [neg_smul, two_smul] at hm ⊢
    have he := congrArg f hm
    have hf : f (-(principalMinus D.pinning + principalMinus D.pinning)) =
        -(f (principalMinus D.pinning) + f (principalMinus D.pinning)) :=
      (map_neg f.toAddEquiv _).trans (congrArg Neg.neg (map_add f.toAddEquiv _ _))
    rw [hf] at he
    dsimp [f] at he
    rw [Lie.baseChangeGaloisEquiv_lie k K σ G, D.baseChangeGaloisEquiv_principalH σ] at he
    exact he
  · have he := congrArg f hbr
    dsimp [f] at he
    rw [Lie.baseChangeGaloisEquiv_lie k K σ G, D.baseChangeGaloisEquiv_principalH σ,
      D.baseChangeGaloisEquiv_principalPlus σ] at he
    exact he
  · intro h0
    rw [hnil h0]
    exact map_zero f.toAddEquiv

/-- Membership in the Kostant slice over the field of definition of the pinning is the
vanishing of the bracket of the translate with the pinned sum. -/
theorem inKostantSlice_iff (x : Additive (lieKernel G_K K)) :
    InKostantSlice D.pinning x ↔ ⁅principalPlus D.pinning, x - principalMinus D.pinning⁆ = 0 := by
  have hid : (fun y : Additive (lieKernel G_K K) =>
      lieKernelMapLinear G_K (Algebra.ofId K K) y) = id :=
    funext fun _ => Lie.kernelCoefficientMap_id _ _
  unfold InKostantSlice
  rw [show ⇑(lieKernelMapLinear G_K (Algebra.ofId K K)) = id from hid,
    id_eq, Set.image_id, Submodule.span_eq, principalCentralizer, LinearMap.mem_ker,
    LieAlgebra.ad_apply]

/-- The Galois map preserves the Kostant slice in good characteristic. -/
theorem inKostantSlice_baseChangeGaloisEquiv (hc : GoodCharacteristic K D.pinning.base)
    (σ : K ≃ₐ[k] K) {x : Additive (lieKernel G_K K)} (hx : InKostantSlice D.pinning x) :
    InKostantSlice D.pinning (Lie.baseChangeGaloisEquiv k K G σ x) := by
  have := D.locallyOfFiniteType
  rw [inKostantSlice_iff] at hx ⊢
  let f := Lie.baseChangeGaloisEquiv k K G σ
  have hz : f 0 = 0 := map_zero f.toAddEquiv
  have hs : f (x - principalMinus D.pinning) = f x - f (principalMinus D.pinning) :=
    map_sub f.toAddEquiv _ _
  have he := (congrArg f hx).trans hz
  dsimp [f] at he hs
  rw [Lie.baseChangeGaloisEquiv_lie k K σ G, D.baseChangeGaloisEquiv_principalPlus σ, hs,
    D.baseChangeGaloisEquiv_principalMinus hc σ] at he
  exact he

end GaloisCompatiblePinningData

/-- Galois stability of the Kostant slice of a Galois-compatible pinning
(`GaloisKostantSliceStatement`). -/
theorem galoisKostantSlice : GaloisKostantSliceStatement.{u} := by
  intro k K _ _ _ G _ D hc σ Y hY
  exact D.inKostantSlice_baseChangeGaloisEquiv hc σ hY

end Langlands.GroupScheme
