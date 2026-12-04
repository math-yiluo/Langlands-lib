import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Rational.SteinbergCompatibleRootMaps
import Langlands.GroupScheme.Rational.SteinbergCanonicalRepresentatives
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Reductive.PinningGroupIsoTransport
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.AbelianScheme.Tate.BaseChangeCoherence

/-! # Galois-compatible pinnings restricted to an intermediate field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

attribute [local instance] GaloisPinningData.baseChangeIsAffineHom

/-- Character transport along the identity isomorphism is the identity. -/
theorem characterLattice.congr_refl {S : Scheme.{u}} {T : CommGroupScheme S}
    (χ : characterLattice T) : characterLattice.congr (Iso.refl T) χ = χ := by
  rw [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp]

/-- Character transport along a composite isomorphism is the composite transport. -/
theorem characterLattice.congr_trans {S : Scheme.{u}} {T T' T'' : CommGroupScheme S}
    (e : T ≅ T') (e' : T' ≅ T'') (χ : characterLattice T) :
    characterLattice.congr (e ≪≫ e') χ =
      characterLattice.congr e' (characterLattice.congr e χ) := by
  rw [characterLattice.congr_apply, characterLattice.congr_apply,
    characterLattice.congr_apply, Iso.trans_inv, Category.assoc]

namespace SplitPinning

variable {F : Type u} [Field F] {H H' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [IsAffineHom H'.X.hom] (p : SplitPinning H) (f : H ≅ H')

/-- The transported simple-root vectors are the images under the differential, with the
field itself as coefficient ring. -/
theorem mapGroupIso_rootVector_field (a : p.base.support) :
    (p.mapGroupIso f).pinning.rootVector a =
      Lie.targetMapLinear f.hom F (p.pinning.rootVector a) :=
  rfl

/-- An action on the simple roots of a pinning, read as an action on the simple roots of
the transported pinning (the base is unchanged). -/
def mapGroupIsoAction {Γ : Type*} [Monoid Γ] (ρ : Γ →* Equiv.Perm p.base.support) :
    Γ →* Equiv.Perm (p.mapGroupIso f).base.support :=
  ρ

@[simp] theorem mapGroupIsoAction_apply {Γ : Type*} [Monoid Γ]
    (ρ : Γ →* Equiv.Perm p.base.support) (g : Γ) (a : p.base.support) :
    p.mapGroupIsoAction f ρ g a = ρ g a :=
  rfl

omit [IsAffineHom H'.X.hom] in
private theorem subgroup_comp_iso (χ : characterLattice p.torus) :
    (RelativeRoot.subgroup p.inclusion χ).comap f.inv =
      RelativeRoot.subgroup (p.inclusion ≫ f.hom) χ := by
  have h : (p.inclusion ≫ f.hom) ≫ f.symm.hom =
      CommGroupScheme.groupHom (CategoryTheory.Iso.refl p.torus).hom ≫ p.inclusion := by
    change (p.inclusion ≫ f.hom) ≫ f.inv = 𝟙 p.torus.toGrp ≫ p.inclusion
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hc := RelativeRoot.subgroup_comap_of_transport (CategoryTheory.Iso.refl p.torus) f.symm h χ
  rw [characterLattice.congr_refl] at hc
  exact hc

namespace NormalizedRootParametrization

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of F) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) 1

variable {p} {a : p.base.support} (x : p.NormalizedRootParametrization a)

/-- A normalized simple-root map followed by an isomorphism of the ambient group is a
normalized simple-root map of the transported pinning. -/
def mapGroupIso : (p.mapGroupIso f).NormalizedRootParametrization a where
  hom := x.hom ≫ f.hom
  represents := by
    have h := x.represents.comp_iso f
    rw [subgroup_comp_iso p f] at h
    exact h
  isClosedSubgroup := x.isClosedSubgroup.comp_iso f
  torus_equivariant T t c := by
    have h := congrArg (fun y => y ≫ f.hom.hom.hom) (x.torus_equivariant T t c)
    simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc] at h
    change (t ≫ p.inclusion.hom.hom ≫ f.hom.hom.hom) *
        (VectorGroup.scalarPoint (CommRingCat.of F) T c ≫ x.hom.hom.hom ≫ f.hom.hom.hom) *
        (t ≫ p.inclusion.hom.hom ≫ f.hom.hom.hom)⁻¹ =
      VectorGroup.scalarPoint (CommRingCat.of F) T
        (VectorGroup.charValue (p.rootDatum.root a) T t * c) ≫ x.hom.hom.hom ≫ f.hom.hom.hom
    exact h
  derivative := by
    change Lie.targetMapLinear (x.hom ≫ f.hom) (CommRingCat.of F)
        (VectorGroup.standardEpsilon F) =
      Lie.targetMapLinear f.hom (CommRingCat.of F) (p.pinning.rootVector a)
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, x.derivative]

@[simp] theorem mapGroupIso_hom : (x.mapGroupIso f).hom = x.hom ≫ f.hom := rfl

/-- The unit point of the transported map is the image of the original unit point. -/
theorem mapGroupIso_unitPoint :
    (x.mapGroupIso f).unitPoint = rationalPoints.map f.hom x.unitPoint := by
  rw [unitPoint_eq, unitPoint_eq, rationalPoints.map_apply]
  change VectorGroup.scalarPoint (CommRingCat.of F) _ 1 ≫ (x.hom ≫ f.hom).hom.hom =
    (VectorGroup.scalarPoint (CommRingCat.of F) _ 1 ≫ x.hom.hom.hom) ≫ f.hom.hom.hom
  rw [Category.assoc]
  rfl

end NormalizedRootParametrization

end SplitPinning

/-! ### Semilinear Lie transport along a field tower -/


section GroupTransportCompat

variable {ℓ K : Type u} [Field ℓ] [Field K] [Algebra ℓ K]
  {G' : GroupScheme (Spec (CommRingCat.of ℓ))} [IsAffineHom G'.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj G').X.hom]

/-- Galois compatibility of the simple-root vectors of a pinning transported to a
base-changed group, tested on the images of the original simple-root vectors. -/
theorem SplitPinning.rootVectorsGaloisCompatible_mapGroupIso (p : SplitPinning H)
    (f : H ≅ (GroupScheme.baseChange (algebraBaseMap ℓ K)).obj G')
    (ρ : (K ≃ₐ[ℓ] K) →* Equiv.Perm p.base.support)
    (h : ∀ (σ : K ≃ₐ[ℓ] K) (a : p.base.support),
      Lie.baseChangeGaloisEquiv ℓ K G' σ (Lie.targetMapLinear f.hom K (p.pinning.rootVector a)) =
        Lie.targetMapLinear f.hom K (p.pinning.rootVector (ρ σ a))) :
    SplitPinning.RootVectorsGaloisCompatible ℓ K (p.mapGroupIso f)
      (p.mapGroupIsoAction f ρ) := fun σ a =>
  (congrArg (Lie.baseChangeGaloisEquiv ℓ K G' σ) (p.mapGroupIso_rootVector_field f a)).trans
    ((h σ a).trans (p.mapGroupIso_rootVector_field f (ρ σ a)).symm)

end GroupTransportCompat

section LieTower

variable (k ℓ K : Type u) [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "G_ℓ" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k ℓ)) G
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "G_ℓK" => CategoryTheory.Functor.obj
  (GroupScheme.baseChange (algebraBaseMap ℓ K)) (G_ℓ)

private theorem groupTowerIsoOf_inv_fst' {S U V : Scheme.{u}} (b' : U ⟶ S) (j' : V ⟶ U)
    (H : GroupScheme S) (c' : V ⟶ S) (hc' : j' ≫ b' = c') :
    (StarActionFiniteStage.groupTowerIsoOf b' j' c' hc' H).inv.hom.hom.left ≫
        pullback.fst H.X.hom c' =
      pullback.fst (pullback.snd H.X.hom b') j' ≫ pullback.fst H.X.hom b' := by
  subst c'
  rw [StarActionFiniteStage.groupTowerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact baseChangeCompIso_inv_fst b' j' H

omit [IsAffineHom G.X.hom] in
private theorem groupTowerIso_hom_fst :
    (groupTowerIso k ℓ K G).hom.hom.hom.left ≫
        pullback.fst (G_ℓ).X.hom (algebraBaseMap ℓ K) ≫
          pullback.fst G.X.hom (algebraBaseMap k ℓ) =
      pullback.fst G.X.hom (algebraBaseMap k K) := by
  have hinv : (groupTowerIso k ℓ K G).inv.hom.hom.left ≫
      pullback.fst G.X.hom (algebraBaseMap k K) =
        pullback.fst (G_ℓ).X.hom (algebraBaseMap ℓ K) ≫
          pullback.fst G.X.hom (algebraBaseMap k ℓ) :=
    groupTowerIsoOf_inv_fst' _ _ G _ _
  rw [← hinv, ← Category.assoc]
  change ((groupTowerIso k ℓ K G).hom ≫ (groupTowerIso k ℓ K G).inv).hom.hom.left ≫ _ = _
  rw [Iso.hom_inv_id]
  exact Category.id_comp _

omit [IsAffineHom G.X.hom] in
private theorem kernelBaseChangeLinearEquiv_left' (k' K' : Type u) [Field k'] [Field K']
    [Algebra k' K'] (H : GroupScheme (Spec (CommRingCat.of k'))) [IsAffineHom H.X.hom]
    (A : Type u) [CommRing A] [Algebra k' A] [Algebra K' A] [IsScalarTower k' K' A]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k' K')).obj H).X.hom]
    (x : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k' K')).obj H) A)) :
    ((Lie.kernelBaseChangeLinearEquiv k' K' H A x).toMul.val).left =
      x.toMul.val.left ≫ pullback.fst H.X.hom (algebraBaseMap k' K') :=
  Lie.affineBaseChangeEquiv_left k' K' H (DualNumber A) x.toMul.val

omit [IsAffineHom G.X.hom] in
private theorem targetMapLinear_left {R : CommRingCat.{u}} {H H' : GroupScheme (Spec R)}
    [IsAffineHom H.X.hom] [IsAffineHom H'.X.hom] (φ : H ⟶ H') (A : Type u) [CommRing A]
    [Algebra R A] (x : Additive (lieKernel H A)) :
    ((Lie.targetMapLinear φ A x).toMul.val).left = x.toMul.val.left ≫ φ.hom.hom.left :=
  rfl

omit [Algebra k K] [IsScalarTower k ℓ K] in
private theorem kbcLeft_ℓK (y : Additive (lieKernel (G_ℓK) K)) :
    ((Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K y).toMul.val).left =
      y.toMul.val.left ≫ pullback.fst (G_ℓ).X.hom (algebraBaseMap ℓ K) :=
  kernelBaseChangeLinearEquiv_left' ℓ K (G_ℓ) K y

private theorem kbcLeft_kℓ (y : Additive (lieKernel (G_ℓ) K)) :
    ((Lie.kernelBaseChangeLinearEquiv k ℓ G K y).toMul.val).left =
      y.toMul.val.left ≫ pullback.fst G.X.hom (algebraBaseMap k ℓ) :=
  kernelBaseChangeLinearEquiv_left' k ℓ G K y

private theorem kbcLeft_kK (x : Additive (lieKernel (G_K) K)) :
    ((Lie.kernelBaseChangeLinearEquiv k K G K x).toMul.val).left =
      x.toMul.val.left ≫ pullback.fst G.X.hom (algebraBaseMap k K) :=
  kernelBaseChangeLinearEquiv_left' k K G K x

private theorem towerTargetLeft (x : Additive (lieKernel (G_K) K)) :
    ((Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K x).toMul.val).left =
      x.toMul.val.left ≫ (groupTowerIso k ℓ K G).hom.hom.hom.left :=
  targetMapLinear_left (groupTowerIso k ℓ K G).hom K x

private theorem kbcLeft_tower (y : Additive (lieKernel (G_ℓK) K)) :
    ((Lie.kernelBaseChangeLinearEquiv k ℓ G K
        (Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K y)).toMul.val).left =
      y.toMul.val.left ≫ pullback.fst (G_ℓ).X.hom (algebraBaseMap ℓ K) ≫
        pullback.fst G.X.hom (algebraBaseMap k ℓ) := by
  rw [kbcLeft_kℓ, kbcLeft_ℓK, Category.assoc]


/-- The two pullback comparisons of Lie kernels, through `G ×ₖ ℓ` and directly, agree with
the differential of the tower isomorphism `G_K ≅ (G_ℓ)_K`. -/
theorem Lie.kernelBaseChange_groupTowerIso (x : Additive (lieKernel (G_K) K)) :
    Lie.kernelBaseChangeLinearEquiv k ℓ G K (Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K
        (Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K x)) =
      Lie.kernelBaseChangeLinearEquiv k K G K x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  refine (kbcLeft_tower k ℓ K G _).trans ?_
  refine Eq.trans ?_ (kbcLeft_kK k K G x).symm
  refine (congrArg (· ≫ _) (towerTargetLeft k ℓ K G x)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (x.toMul.val.left ≫ ·) (groupTowerIso_hom_fst k ℓ K G)

private theorem kbc_tower_galois (σ : K ≃ₐ[ℓ] K) (y : Additive (lieKernel (G_ℓK) K)) :
    Lie.kernelBaseChangeLinearEquiv k ℓ G K (Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K
        (Lie.baseChangeGaloisEquiv ℓ K (G_ℓ) σ y)) =
      lieKernelMapLinear G (σ.toAlgHom.restrictScalars k)
        (Lie.kernelBaseChangeLinearEquiv k ℓ G K
          (Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K y)) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_naturality]

omit [Algebra ℓ K] [IsScalarTower k ℓ K] in
private theorem kbc_galois (τ : K ≃ₐ[k] K) (x : Additive (lieKernel (G_K) K)) :
    Lie.kernelBaseChangeLinearEquiv k K G K (Lie.baseChangeGaloisEquiv k K G τ x) =
      lieKernelMapLinear G τ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k K G K x) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]

private theorem restrictScalars_toAlgHom (σ : K ≃ₐ[ℓ] K) :
    σ.toAlgHom.restrictScalars k = (σ.restrictScalars k).toAlgHom :=
  AlgHom.ext fun _ => rfl

/-- **Tower compatibility of semilinear Lie transport.** For `σ ∈ Aut_ℓ(K)`, the
differential of `G_K ≅ (G_ℓ)_K` intertwines the semilinear Galois map of `σ` computed
over `k` with the one computed over `ℓ`. -/
theorem Lie.baseChangeGaloisEquiv_groupTowerIso (σ : K ≃ₐ[ℓ] K)
    (x : Additive (lieKernel (G_K) K)) :
    Lie.baseChangeGaloisEquiv ℓ K (G_ℓ) σ
        (Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K x) =
      Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K
        (Lie.baseChangeGaloisEquiv k K G (σ.restrictScalars k) x) := by
  apply (Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K).injective
  apply (Lie.kernelBaseChangeLinearEquiv k ℓ G K).injective
  refine (kbc_tower_galois k ℓ K G σ _).trans ?_
  refine Eq.trans ?_ (Lie.kernelBaseChange_groupTowerIso k ℓ K G _).symm
  rw [Lie.kernelBaseChange_groupTowerIso, kbc_galois, restrictScalars_toAlgHom]

section RootVectorTower

variable {k ℓ K G} (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
  (ρ : (K ≃ₐ[k] K) →* Equiv.Perm p.base.support)

private theorem towerRV_chain (h : SplitPinning.RootVectorsGaloisCompatible k K p ρ)
    (σ : K ≃ₐ[ℓ] K) (a : p.base.support) :
    Lie.baseChangeGaloisEquiv ℓ K (G_ℓ) σ
        (Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K (p.pinning.rootVector a)) =
      Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K
        (p.pinning.rootVector ((ρ.comp (AlgEquiv.restrictScalarsHom k)) σ a)) :=
  (Lie.baseChangeGaloisEquiv_groupTowerIso k ℓ K G σ _).trans
    (congrArg (Lie.targetMapLinear (groupTowerIso k ℓ K G).hom K) (h (σ.restrictScalars k) a))

/-- **Restricted compatibility of simple-root vectors.** If the simple-root vectors of a
split pinning of `G_K` are compatible with semilinear Lie transport for `Aut_k(K)` and an
action `ρ`, then the transported pinning of `(G ×ₖ ℓ)_K` has simple-root vectors compatible
for `Aut_ℓ(K)` and the restricted action. -/
theorem SplitPinning.rootVectorsGaloisCompatible_groupTowerIso
    (h : SplitPinning.RootVectorsGaloisCompatible k K p ρ) :
    SplitPinning.RootVectorsGaloisCompatible ℓ K (G := G_ℓ)
      (p.mapGroupIso (groupTowerIso k ℓ K G))
      (p.mapGroupIsoAction (groupTowerIso k ℓ K G)
        (ρ.comp (AlgEquiv.restrictScalarsHom k))) :=
  SplitPinning.rootVectorsGaloisCompatible_mapGroupIso p (groupTowerIso k ℓ K G)
    (ρ.comp (AlgEquiv.restrictScalarsHom k)) (towerRV_chain p ρ h)

end RootVectorTower

end LieTower

/-! ### The restricted Galois-compatible pinning -/

namespace GaloisCompatiblePinningData

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local notation "G_ℓ" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k ℓ)) G
local notation "f" => groupTowerIso k ℓ K G
local notation "e" => torusTowerIso k ℓ K P.torus

variable (ℓ) in
/-- The split pinning of `(G ×ₖ ℓ)_K` carried from that of `G_K` by the tower isomorphism. -/
abbrev towerPinning : SplitPinning ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (G_ℓ)) :=
  P.pinning.mapGroupIso f

variable (ℓ) in
/-- The torus identification of the restricted pinning. -/
abbrev towerTorusIso : (P.towerPinning ℓ).torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) :=
  P.torusIso ≪≫ e

variable (ℓ) in
theorem tower_inclusion_eq :
    (P.towerPinning ℓ).inclusion = CommGroupScheme.groupHom (P.towerTorusIso ℓ).hom ≫
      (GroupScheme.baseChange (algebraBaseMap ℓ K)).map
        ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) := by
  change P.pinning.inclusion ≫ (f).hom = _
  rw [P.inclusion_eq, Category.assoc, torusTowerIso_square, Iso.trans_hom,
    ← Category.assoc]
  rfl

variable (ℓ) in
/-- The Galois action restricted to `Aut_ℓ(K)`. -/
abbrev towerAction : (K ≃ₐ[ℓ] K) →* Equiv.Perm (P.towerPinning ℓ).base.support :=
  P.pinning.mapGroupIsoAction f (P.action.comp (AlgEquiv.restrictScalarsHom k))

variable (ℓ) in
theorem tower_action_root (σ : K ≃ₐ[ℓ] K) (a : (P.towerPinning ℓ).base.support) :
    characterLattice.congr (P.towerTorusIso ℓ)
        ((P.towerPinning ℓ).rootDatum.root (P.towerAction ℓ σ a)) =
      characterLattice.galoisRepresentation ℓ K
        ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) σ
        (characterLattice.congr (P.towerTorusIso ℓ) ((P.towerPinning ℓ).rootDatum.root a)) := by
  change characterLattice.congr (P.torusIso ≪≫ e)
      (P.pinning.rootDatum.root (P.action (σ.restrictScalars k) a).1) =
    characterLattice.galoisRepresentation ℓ K _ σ
      (characterLattice.congr (P.torusIso ≪≫ e) (P.pinning.rootDatum.root a.1))
  rw [characterLattice.congr_trans, characterLattice.congr_trans, P.action_root]
  exact characterTowerEquiv_galoisRepresentation k ℓ K P.torus σ _

variable (ℓ) in
theorem tower_rootVectors_compatible :
    SplitPinning.RootVectorsGaloisCompatible ℓ K (P.towerPinning ℓ) (P.towerAction ℓ) :=
  SplitPinning.rootVectorsGaloisCompatible_groupTowerIso P.pinning P.action
    P.rootVectors_compatible

variable (ℓ) in
/-- The normalized simple-root maps carried by the tower isomorphism. -/
abbrev towerRootMaps : (P.towerPinning ℓ).NormalizedSimpleRootParametrizations :=
  fun a => (P.rootMaps a).mapGroupIso f

variable (ℓ) in
theorem tower_rootMaps_compatible :
    SplitPinning.RootMapsGaloisCompatible ℓ K (P.towerPinning ℓ) (P.towerRootMaps ℓ)
      (P.towerAction ℓ) :=
  SplitPinning.rootMapsGaloisCompatible_of_rootVectors ℓ K (G := G_ℓ)
    (P.towerPinning ℓ) (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)
    (P.towerTorusIso ℓ) (P.tower_inclusion_eq ℓ) (P.towerAction ℓ) (P.tower_action_root ℓ)
    (P.tower_rootVectors_compatible ℓ) (P.towerRootMaps ℓ)

variable (ℓ) in
/-- **The Galois-compatible pinning over an intermediate field.** For a tower
`k ⊆ ℓ ⊆ K`, a Galois-compatible pinning of `G` over `K` gives one of `G ×ₖ ℓ` over `K`:
the split pinning, the simple-root vectors and the simple-root maps are carried by the
tower isomorphism `G_K ≅ (G ×ₖ ℓ)_K`, the descended torus and inclusion are base changed to
`ℓ`, and the Galois action is restricted to `Aut_ℓ(K)`. -/
def tower : GaloisCompatiblePinningData ℓ K (G_ℓ) where
  pinning := P.towerPinning ℓ
  torus := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus
  inclusion := (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion
  torusIso := P.towerTorusIso ℓ
  inclusion_eq := P.tower_inclusion_eq ℓ
  action := P.towerAction ℓ
  action_root := P.tower_action_root ℓ
  rootVectors_compatible := P.tower_rootVectors_compatible ℓ
  rootMaps := P.towerRootMaps ℓ
  rootMaps_compatible := P.tower_rootMaps_compatible ℓ

variable (ℓ) in
@[simp] theorem tower_pinning : (P.tower ℓ).pinning = P.pinning.mapGroupIso f := rfl

variable (ℓ) in
@[simp] theorem tower_torus :
    (P.tower ℓ).torus = (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus := rfl

variable (ℓ) in
@[simp] theorem tower_inclusion :
    (P.tower ℓ).inclusion = (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion := rfl

variable (ℓ) in
/-- The unit points of the restricted simple-root maps are the images of the original unit
points under the tower isomorphism. -/
theorem tower_rootMaps_unitPoint (a : (P.tower ℓ).pinning.base.support) :
    ((P.tower ℓ).rootMaps a).unitPoint = rationalPoints.map (f).hom (P.rootMaps a).unitPoint :=
  SplitPinning.NormalizedRootParametrization.mapGroupIso_unitPoint (f) (P.rootMaps a)

end GaloisCompatiblePinningData

end Langlands.GroupScheme
