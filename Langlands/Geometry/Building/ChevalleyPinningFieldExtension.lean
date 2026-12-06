import Langlands.GroupScheme.Rational.GaloisCompatiblePinningTower
import Langlands.GroupScheme.Rational.EvenChainFieldBaseChange
import Langlands.GroupScheme.Rational.RootPointLieGalois
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Reductive.PinningScalarCoherence
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.Geometry.Building.GaloisChevalleyOrigin
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTowerProjection

/-! # Extending the splitting field of a Galois-compatible pinning -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.GroupScheme

variable {k K L : Type u} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

private local instance fieldExtensionAffine {S T : Scheme.{u}} (b : T ⟶ S)
    (H : GroupScheme S) [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange b).obj H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom b)
  exact MorphismProperty.pullback_snd _ _ inferInstance

local notation "G_K" => (GroupScheme.baseChange (algebraBaseMap k K)).obj G
local notation "G_L" => (GroupScheme.baseChange (algebraBaseMap k L)).obj G
local notation "g" => groupTowerIso k K L G

namespace Lie

section CoefficientExtension

variable {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {J : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom J.X.hom]

local notation "H_L" => (GroupScheme.baseChange (algebraBaseMap K L)).obj H

private def extendAlongIso (f : J ≅ H_L) (x : lieKernel H K) : lieKernel J L :=
  targetMap f.inv L (kernelFieldExtension (K := L) H x)

variable [Algebra.IsAlgebraic K L] in
private theorem baseChange_mapGroupIso_rootVector (p : SplitPinning H) (f : J ≅ H_L)
    (a : p.base.support) :
    ((p.baseChange (F := L)).mapGroupIso f.symm).pinning.rootVector
        (p.baseChangeSimpleEquiv (F := L) a) =
      Additive.ofMul (extendAlongIso f (p.pinning.rootVector a).toMul) :=
  ((p.baseChange (F := L)).mapGroupIso_rootVector_field f.symm
    (p.baseChangeSimpleEquiv (F := L) a)).trans
    (targetMapLinear_eq_of_toMul_eq f.inv L _ _
      (congrArg (targetMap f.inv L) (p.baseChange_rootVector_kernel (K := L) a)))

end CoefficientExtension

omit [IsAffineHom G.X.hom] in
private theorem groupTowerIso_inv_projection :
    (g).inv.hom.hom.left ≫ pullback.fst G.X.hom (algebraBaseMap k L) =
      pullback.fst (G_K).X.hom (algebraBaseMap K L) ≫ pullback.fst G.X.hom (algebraBaseMap k K) :=
  StarActionFiniteStage.groupTowerIsoOf_inv_projection _ _ _ _ G

private abbrev extendPoint (x : lieKernel G_K K) : lieKernel G_L L := extendAlongIso g x

omit [IsAffineHom G.X.hom] in
private theorem extendPoint_projection (x : lieKernel G_K K) :
    (extendPoint (L := L) x).val.left ≫ pullback.fst G.X.hom (algebraBaseMap k L) =
      Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap K L))) ≫
        x.val.left ≫ pullback.fst G.X.hom (algebraBaseMap k K) := by
  change ((kernelFieldExtension (K := L) G_K x).val.left ≫ (g).inv.hom.hom.left) ≫ _ = _
  rw [Category.assoc, groupTowerIso_inv_projection, ← Category.assoc,
    kernelFieldExtension_val_fst_eq, Category.assoc]

omit [IsAffineHom G.X.hom] in
private theorem kernelBaseChangeEquiv_extendPoint (x : lieKernel G_K K) :
    kernelBaseChangeEquiv k L G L (extendPoint (L := L) x) =
      lieKernelMap G (IsScalarTower.toAlgHom k K L) (kernelBaseChangeEquiv k K G K x) := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  rw [kernelBaseChangeEquiv_val, affineBaseChangeEquiv_left, lieKernelMap_val, affineMap_apply,
    Over.comp_left, kernelBaseChangeEquiv_val, affineBaseChangeEquiv_left]
  exact extendPoint_projection x

/-- Coefficient extension of a split Lie vector, expressed in the direct base change. -/
abbrev extendInTower (x : Additive (lieKernel G_K K)) : Additive (lieKernel G_L L) :=
  Additive.ofMul (extendPoint (L := L) x.toMul)

omit [Algebra K L] [IsScalarTower k K L] in
private theorem project_baseChangeGaloisEquiv (σ : L ≃ₐ[k] L) (x : Additive (lieKernel G_L L)) :
    kernelBaseChangeEquiv k L G L (baseChangeGaloisEquiv k L G σ x).toMul =
      lieKernelMap G σ.toAlgHom (kernelBaseChangeEquiv k L G L x.toMul) := by
  change (kernelBaseChangeLinearEquiv k L G L (baseChangeGaloisEquiv k L G σ x)).toMul = _
  rw [baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
  rfl

omit [IsAffineHom G.X.hom] in
private theorem restrictNormal_coeff [Normal k K] (σ : L ≃ₐ[k] L) (y : lieKernel G K) :
    lieKernelMap G σ.toAlgHom (lieKernelMap G (IsScalarTower.toAlgHom k K L) y) =
      lieKernelMap G (IsScalarTower.toAlgHom k K L)
        (lieKernelMap G (σ.restrictNormal K).toAlgHom y) := by
  have hσ : σ.toAlgHom.comp (IsScalarTower.toAlgHom k K L) =
      (IsScalarTower.toAlgHom k K L).comp (σ.restrictNormal K).toAlgHom :=
    AlgHom.ext fun c => (σ.restrictNormal_commutes K c).symm
  exact (lieKernelMap_comp G _ _ y).symm.trans
    ((congrArg (fun f : K →ₐ[k] L => lieKernelMap G f y) hσ).trans (lieKernelMap_comp G _ _ y))

private theorem project_galois_after_extension (σ : L ≃ₐ[k] L)
    (x : Additive (lieKernel G_K K)) :
    kernelBaseChangeEquiv k L G L
      (baseChangeGaloisEquiv k L G σ (extendInTower (L := L) x)).toMul =
    lieKernelMap G σ.toAlgHom
      (lieKernelMap G (IsScalarTower.toAlgHom k K L) (kernelBaseChangeEquiv k K G K x.toMul)) :=
  (project_baseChangeGaloisEquiv σ (extendInTower (L := L) x)).trans
    (congrArg (lieKernelMap G σ.toAlgHom) (kernelBaseChangeEquiv_extendPoint x.toMul))

private theorem project_extension_after_galois (τ : K ≃ₐ[k] K)
    (x : Additive (lieKernel G_K K)) :
    kernelBaseChangeEquiv k L G L
      (extendInTower (L := L) (baseChangeGaloisEquiv k K G τ x)).toMul =
    lieKernelMap G (IsScalarTower.toAlgHom k K L)
      (lieKernelMap G τ.toAlgHom (kernelBaseChangeEquiv k K G K x.toMul)) :=
  (kernelBaseChangeEquiv_extendPoint (baseChangeGaloisEquiv k K G τ x).toMul).trans
    (congrArg (lieKernelMap G (IsScalarTower.toAlgHom k K L)) (project_baseChangeGaloisEquiv τ x))

/-- Semilinear transport on the extended vector restricts to the action on the smaller field. -/
theorem baseChangeGaloisEquiv_extendInTower [Normal k K] (σ : L ≃ₐ[k] L)
    (x : Additive (lieKernel G_K K)) :
    baseChangeGaloisEquiv k L G σ (extendInTower (L := L) x) =
      extendInTower (baseChangeGaloisEquiv k K G (σ.restrictNormal K) x) :=
  Additive.toMul.injective ((kernelBaseChangeEquiv k L G L).injective
    ((project_galois_after_extension σ x).trans
      ((restrictNormal_coeff σ (kernelBaseChangeEquiv k K G K x.toMul)).trans
        (project_extension_after_galois (σ.restrictNormal K) x).symm)))

end Lie

namespace GaloisCompatiblePinningData

variable [Algebra.IsAlgebraic K L] (P : GaloisCompatiblePinningData k K G)

/-- Base change the split pinning and identify the iterated ambient group with the direct one. -/
def extendedSplitPinning : SplitPinning G_L :=
  (P.pinning.baseChange (F := L)).mapGroupIso (g).symm

/-- The corresponding torus isomorphism to the direct pullback of the descended torus. -/
def extendedTorusIso : (P.extendedSplitPinning (L := L)).torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus :=
  (CommGroupScheme.baseChange (algebraBaseMap K L)).mapIso P.torusIso ≪≫
    (torusTowerIso k K L P.torus).symm

theorem extended_inclusion_eq : (P.extendedSplitPinning (L := L)).inclusion =
    CommGroupScheme.groupHom (P.extendedTorusIso (L := L)).hom ≫
      (GroupScheme.baseChange (algebraBaseMap k L)).map P.inclusion := by
  let F := GroupScheme.baseChange (algebraBaseMap K L)
  let t := CommGroupScheme.groupHom P.torusIso.hom
  let jK := (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion
  let jL := (GroupScheme.baseChange (algebraBaseMap k L)).map P.inclusion
  let e := torusTowerIso k K L P.torus
  have ht := torusTransport_inverse_square e g (torusTowerIso_square k K L P.torus P.inclusion)
  calc
    _ = F.map P.pinning.inclusion ≫ (g).inv := rfl
    _ = F.map (t ≫ jK) ≫ (g).inv := congrArg (fun f => F.map f ≫ (g).inv) P.inclusion_eq
    _ = F.map t ≫ (F.map jK ≫ (g).inv) := by rw [Functor.map_comp, Category.assoc]
    _ = F.map t ≫ (CommGroupScheme.groupHom e.inv ≫ jL) := congrArg (F.map t ≫ ·) ht
    _ = _ := (Category.assoc _ _ _).symm

/-- Simple roots retain their indices under scalar extension. -/
def extendedSimpleEquiv : P.pinning.base.support ≃
    (P.extendedSplitPinning (L := L)).base.support :=
  P.pinning.baseChangeSimpleEquiv (F := L)

theorem extended_rootVector (a : P.pinning.base.support) :
    (P.extendedSplitPinning (L := L)).pinning.rootVector (P.extendedSimpleEquiv (L := L) a) =
      Lie.extendInTower (L := L) (P.pinning.pinning.rootVector a) :=
  Lie.baseChange_mapGroupIso_rootVector P.pinning g a

variable [Normal k K]

/-- The larger Galois group acts on the simple-root set through restriction to the smaller
splitting field. -/
def extendedAction : (L ≃ₐ[k] L) →* Equiv.Perm (P.extendedSplitPinning (L := L)).base.support :=
  (P.extendedSimpleEquiv (L := L)).permCongrHom.toMonoidHom.comp
    (P.action.comp (AlgEquiv.restrictNormalHom K))

@[simp] theorem extendedAction_apply (σ : L ≃ₐ[k] L) (a : P.pinning.base.support) :
    P.extendedAction σ (P.extendedSimpleEquiv (L := L) a) =
      P.extendedSimpleEquiv (L := L) (P.action (σ.restrictNormal K) a) := by
  change P.extendedSimpleEquiv (L := L) (P.action (σ.restrictNormal K)
    ((P.extendedSimpleEquiv (L := L)).symm (P.extendedSimpleEquiv (L := L) a))) = _
  rw [Equiv.symm_apply_apply]

private theorem extended_rootVector_galois (σ : L ≃ₐ[k] L) (a : P.pinning.base.support) :
    Lie.baseChangeGaloisEquiv k L G σ
      ((P.extendedSplitPinning (L := L)).pinning.rootVector (P.extendedSimpleEquiv (L := L) a)) =
    (P.extendedSplitPinning (L := L)).pinning.rootVector
      (P.extendedAction σ (P.extendedSimpleEquiv (L := L) a)) := by
  refine (congrArg (Lie.baseChangeGaloisEquiv k L G σ) (P.extended_rootVector a)).trans ?_
  refine (Lie.baseChangeGaloisEquiv_extendInTower σ (P.pinning.pinning.rootVector a)).trans ?_
  refine (congrArg (Lie.extendInTower (L := L)) (P.rootVectors_compatible (σ.restrictNormal K) a)).trans ?_
  refine (P.extended_rootVector (P.action (σ.restrictNormal K) a)).symm.trans ?_
  exact congrArg (P.extendedSplitPinning (L := L)).pinning.rootVector
    (P.extendedAction_apply σ a).symm

private theorem eq_of_eq_on_equiv {α β V : Type u} (e : α ≃ β) (f h : β → V)
    (he : ∀ a, f (e a) = h (e a)) (b : β) : f b = h b :=
  (e.forall_congr_right (q := fun a => f a = h a)).mp he b

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
theorem extended_rootVectors_compatible (σ : L ≃ₐ[k] L)
    (a : (P.extendedSplitPinning (L := L)).base.support) :
    Lie.baseChangeGaloisEquiv k L G σ ((P.extendedSplitPinning (L := L)).pinning.rootVector a) =
      (P.extendedSplitPinning (L := L)).pinning.rootVector (P.extendedAction σ a) :=
  eq_of_eq_on_equiv (P.extendedSimpleEquiv (L := L))
    (fun s => Lie.baseChangeGaloisEquiv k L G σ
      ((P.extendedSplitPinning (L := L)).pinning.rootVector s))
    (fun s => (P.extendedSplitPinning (L := L)).pinning.rootVector (P.extendedAction σ s))
    (P.extended_rootVector_galois σ) a

omit [Algebra K L] [IsScalarTower k K L] in
private theorem action_root_of_vectors
    (p : SplitPinning G_L) (T₀ : CommGroupScheme (Spec (CommRingCat.of k)))
    (j₀ : T₀.toGrp ⟶ G)
    (E : p.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T₀)
    (hE : p.inclusion = CommGroupScheme.groupHom E.hom ≫
      (GroupScheme.baseChange (algebraBaseMap k L)).map j₀)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T₀).toGrp)
    (ρ : (L ≃ₐ[k] L) →* Equiv.Perm p.base.support)
    (σ : L ≃ₐ[k] L) (a : p.base.support)
    (hρ : Lie.baseChangeGaloisEquiv k L G σ (p.pinning.rootVector a) =
      p.pinning.rootVector (ρ σ a)) :
    characterLattice.congr E (p.rootDatum.root (ρ σ a)) =
      characterLattice.galoisRepresentation k L T₀ σ
        (characterLattice.congr E (p.rootDatum.root a)) := by
  let j := (GroupScheme.baseChange (algebraBaseMap k L)).map j₀
  let χ (t : p.base.support) := characterLattice.congr E (p.rootDatum.root t)
  have hj : CommGroupScheme.groupHom E.inv ≫ p.inclusion = j := by
    rw [hE, ← Category.assoc]
    change CommGroupScheme.groupHom (E.inv ≫ E.hom) ≫ j = j
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  have hx (t : p.base.support) : p.pinning.rootVector t ∈ weightSpace j (χ t) := by
    have h := mem_weightSpace_precomp_torus_hom p.inclusion (p.rootDatum.root t) E.inv
      (p.pinning.rootVector_mem t)
    rwa [hj] at h
  have hGal := RelativeRoot.galois_mem_weightSpace k L G j₀ σ (hx a)
  change Lie.baseChangeGaloisEquiv k L G σ (p.pinning.rootVector a) ∈ _ at hGal
  rw [hρ] at hGal
  have : Smooth (G_L).X.hom := p.isConnectedReductive.smooth
  change χ (ρ σ a) = _
  by_contra hn
  have hdis := weightSpace_disjoint hT j hn
  have hz := (Submodule.disjoint_def.mp hdis) (p.pinning.rootVector (ρ σ a)) (hx _) hGal
  exact p.pinning.rootVector_ne_zero _ hz

theorem extended_action_root (σ : L ≃ₐ[k] L) (a : (P.extendedSplitPinning (L := L)).base.support) :
    characterLattice.congr (P.extendedTorusIso (L := L))
      ((P.extendedSplitPinning (L := L)).rootDatum.root (P.extendedAction σ a)) =
    characterLattice.galoisRepresentation k L P.torus σ
      (characterLattice.congr (P.extendedTorusIso (L := L))
        ((P.extendedSplitPinning (L := L)).rootDatum.root a)) :=
  action_root_of_vectors _ P.torus P.inclusion P.extendedTorusIso P.extended_inclusion_eq
    (IsSplitTorus.baseChange_fieldTower k K L P.torus.toGrp P.isSplitTorus_baseChange)
    P.extendedAction σ a (P.extended_rootVectors_compatible σ a)

omit [Normal k K] in
/-- The extended simple-root maps are the scalar extensions of the smaller field's maps,
transported by the ambient group isomorphism and indexed by the extended simple roots. -/
def extendedRootMaps : (P.extendedSplitPinning (L := L)).NormalizedSimpleRootParametrizations :=
  Equiv.piCongrLeft (P.extendedSplitPinning (L := L)).NormalizedRootParametrization
    (P.extendedSimpleEquiv (L := L))
    (fun a => ((P.rootMaps a).fieldBaseChange (F := L)).mapGroupIso (g).symm)

omit [Normal k K] in
theorem extendedRootMaps_apply (a : P.pinning.base.support) :
    P.extendedRootMaps (P.extendedSimpleEquiv (L := L) a) =
      ((P.rootMaps a).fieldBaseChange (F := L)).mapGroupIso (g).symm :=
  Equiv.piCongrLeft_apply_apply (P.extendedSplitPinning (L := L)).NormalizedRootParametrization
    (P.extendedSimpleEquiv (L := L)) _ a

omit [Algebra K L] [IsScalarTower k K L] in
private theorem rootVectorsCompatible_of_forall
    (p : SplitPinning G_L) (ρ : (L ≃ₐ[k] L) →* Equiv.Perm p.base.support)
    (h : ∀ (σ : L ≃ₐ[k] L) (a : p.base.support),
      Lie.baseChangeGaloisEquiv k L G σ (p.pinning.rootVector a) =
        p.pinning.rootVector (ρ σ a)) :
    SplitPinning.RootVectorsGaloisCompatible k L (G := G) p ρ :=
  h

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
private theorem extendedRootVectors_law :
    SplitPinning.RootVectorsGaloisCompatible k L (G := G)
      (P.extendedSplitPinning (L := L)) P.extendedAction :=
  rootVectorsCompatible_of_forall (P.extendedSplitPinning (L := L)) P.extendedAction
    (P.extended_rootVectors_compatible (L := L))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
private theorem extendedRootMaps_compatible :
    SplitPinning.RootMapsGaloisCompatible k L (G := G) (P.extendedSplitPinning (L := L))
      P.extendedRootMaps P.extendedAction :=
  SplitPinning.rootMapsGaloisCompatible_of_rootVectors k L (G := G)
    (P.extendedSplitPinning (L := L)) (T := P.torus) P.inclusion P.extendedTorusIso
    P.extended_inclusion_eq P.extendedAction P.extended_action_root P.extendedRootVectors_law
    P.extendedRootMaps

set_option maxHeartbeats 650000 in
/-- A Galois-compatible pinning remains compatible over a larger splitting field. -/
def extendSplittingField : GaloisCompatiblePinningData k L G where
  pinning := P.extendedSplitPinning (L := L)
  torus := P.torus
  inclusion := P.inclusion
  torusIso := P.extendedTorusIso
  inclusion_eq := P.extended_inclusion_eq
  action := P.extendedAction
  action_root := P.extended_action_root
  rootVectors_compatible := P.extendedRootVectors_law
  rootMaps := P.extendedRootMaps
  rootMaps_compatible := P.extendedRootMaps_compatible

end GaloisCompatiblePinningData

end Langlands.GroupScheme
