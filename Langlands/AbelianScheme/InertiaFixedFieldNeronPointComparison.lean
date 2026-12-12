import Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecializationEquivariance

/-! # Restriction and reduction of Néron points over the inertia fixed field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.NeronBaseChange

private def precomposePointsIso {S : Scheme.{u}} {T T' : Over S} (e : T ≅ T')
    (G : Grp (Over S)) : (T' ⟶ G.X) ≃* (T ⟶ G.X) where
  toFun x := e.hom ≫ x
  invFun x := e.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := MonObj.comp_mul _ _ _

private def baseChangeSectionPointsEquiv {S S' : Scheme.{u}} (b : S' ⟶ S) (G : Grp (Over S)) :
    (Over.mk (𝟙 S') ⟶ ((Over.pullback b).mapGrp.obj G).X) ≃* (Over.mk b ⟶ G.X) :=
  (baseChangePointsEquiv b G (Over.mk (𝟙 S'))).trans
    (precomposePointsIso (Over.isoMk (Iso.refl _) (by simp)) G)

private theorem baseChangeSectionPointsEquiv_left {S S' : Scheme.{u}} (b : S' ⟶ S)
    (G : Grp (Over S)) (x : Over.mk (𝟙 S') ⟶ ((Over.pullback b).mapGrp.obj G).X) :
    (baseChangeSectionPointsEquiv b G x).left = x.left ≫ pullback.fst G.X.hom b := by
  change 𝟙 S' ≫ (x.left ≫ pullback.fst G.X.hom b) = _
  exact Category.id_comp _

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "V" => 𝒪[K]
local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "β" => Spec.algebraMap V W
local notation "γ" => NeronModelInfra.specGenericFibreInclusion V K
local notation "γₑ" => NeronModelInfra.specGenericFibreInclusion W E
local notation "t" => Spec.algebraMap E Ω
local notation "s" => t ≫ Spec.algebraMap K E
local notation "δ" => geometricSpecialPoint V
local notation "δₑ" => geometricSpecialPoint W
local notation "ι" => inertiaFixedFieldGeometricGenericPoint K Ω

private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : IsScalarTower V W E := IsScalarTower.of_algebraMap_eq' rfl
private local instance : IsAlgClosed (ResidueField W) :=
  (inertiaFixedFieldStrictTrait K Ω).2.2.1.isAlgClosed

section Residue

private local instance : NontriviallyNormedField K := localNormedField K
private local instance : IsUltrametricDist K := localNormedField_ultrametric K
private local instance : CompleteSpace K := localNormedField_complete K

private def geometricResidueEmbedding : ResidueField W →+* AlgebraicClosure 𝓀[K] :=
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  (residueClosureEquiv K Ω).toRingHom.comp (residueInclusion K Ω E).toRingHom

private theorem geometricResidueEmbedding_comp :
    (geometricResidueEmbedding K Ω).comp (residue W) =
      inertiaFixedFieldGeometricResidueMap K Ω := rfl

private theorem geometricResidueEmbedding_bijective :
    Function.Bijective (geometricResidueEmbedding K Ω) := by
  let : Algebra (ResidueField W) (AlgebraicClosure 𝓀[K]) :=
    (geometricResidueEmbedding K Ω).toAlgebra
  have : IsScalarTower (ResidueField V) (ResidueField W) (AlgebraicClosure 𝓀[K]) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap 𝓀[K] (AlgebraicClosure 𝓀[K]) (residue V v) =
      geometricResidueEmbedding K Ω (algebraMap (ResidueField V) (ResidueField W) (residue V v))
    rw [ResidueField.algebraMap_residue]
    change _ = ((geometricResidueEmbedding K Ω).comp (residue W)) (algebraMap V W v)
    rw [geometricResidueEmbedding_comp]
    exact (DFunLike.congr_fun (inertiaFixedFieldGeometricResidueMap_base K Ω) v).symm
  have : Algebra.IsAlgebraic (ResidueField W) (AlgebraicClosure 𝓀[K]) :=
    Algebra.IsAlgebraic.tower_top (K := ResidueField V) (ResidueField W)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- The residue projection of the strict trait determines an isomorphism from the geometric
special point of the original trait to that of the strict trait. -/
def inertiaFixedFieldGeometricResidueSpecIso :
    Spec (.of (AlgebraicClosure 𝓀[K])) ≅ Spec (.of (AlgebraicClosure (ResidueField W))) :=
  let e := RingEquiv.ofBijective (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W)))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f := RingEquiv.ofBijective (geometricResidueEmbedding K Ω)
    (geometricResidueEmbedding_bijective K Ω)
  Scheme.Spec.mapIso (e.symm.trans f).toCommRingCatIso.op

theorem inertiaFixedFieldGeometricResidueSpecIso_comp :
    (inertiaFixedFieldGeometricResidueSpecIso K Ω).hom ≫ δₑ =
      inertiaFixedFieldGeometricSpecialPoint K Ω := by
  let e := RingEquiv.ofBijective (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W)))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f := RingEquiv.ofBijective (geometricResidueEmbedding K Ω)
    (geometricResidueEmbedding_bijective K Ω)
  change Spec.map (CommRingCat.ofHom (e.symm.trans f).toRingHom) ≫ δₑ = _
  simp only [geometricSpecialPoint, Spec.algebraMap, inertiaFixedFieldGeometricSpecialPoint,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g : W →+* AlgebraicClosure 𝓀[K] => Spec.map (CommRingCat.ofHom g))
  ext x
  change f (e.symm (e (residue W x))) = inertiaFixedFieldGeometricResidueMap K Ω x
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun (geometricResidueEmbedding_comp K Ω) x

end Residue

theorem inertiaFixedFieldGeometricGenericPoint_comp :
    ι ≫ β = s ≫ γ := by
  have he : Spec.algebraMap W E = γₑ := (NeronModelInfra.specGenericFibreInclusion_eq W E).symm
  rw [inertiaFixedFieldGeometricGenericPoint, he, Category.assoc, genericSquare V K W E,
    Category.assoc]

section PointComparison

set_option maxHeartbeats 800000

variable {A : AbelianScheme (Spec (.of K))}

local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N

/-- Integral points of the strict model are points of the original model over its base
change to the integers of the inertia fixed field. -/
def inertiaFixedFieldIntegralPointsEquiv (N : NeronModel V K A) :
    (Over.mk (𝟙 (Spec (.of W))) ⟶ (Nₑ[N]).group.toGrp.X) ≃* (Over.mk β ⟶ N.group.toGrp.X) :=
  baseChangeSectionPointsEquiv β N.group.toGrp

private def genericPointsComparison (N : NeronModel V K A) :
    (Over.mk s ⟶ A.toGrp.X) ≃* (Over.mk (s ≫ γ) ⟶ N.group.toGrp.X) :=
  (MulEquiv.ofBijective (postcompPoints _ (CommGroupScheme.groupIso N.genericIso).hom)
    (postcompPoints_bijective _ (CommGroupScheme.groupIso N.genericIso))).trans
    (baseChangePointsEquiv γ N.group.toGrp (Over.mk s))

/-- Restriction of points over the integers of the inertia fixed field to the geometric
generic fibre, using the generic identification of the original Néron model. -/
def inertiaFixedFieldRestrictionOfPoints (N : NeronModel V K A) :
    (Over.mk β ⟶ N.group.toGrp.X) →* (Over.mk s ⟶ A.toGrp.X) :=
  (genericPointsComparison K Ω N).symm.toMonoidHom.comp
    (precompPoints (Over.homMk ι (inertiaFixedFieldGeometricGenericPoint_comp K Ω))
      N.group.toGrp)

private theorem genericPointsComparison_left (N : NeronModel V K A) (x : Over.mk s ⟶ A.toGrp.X) :
    (genericPointsComparison K Ω N x).left =
      x.left ≫ CommGroupScheme.hom N.genericIso.hom ≫ pullback.fst N.group.toGrp.X.hom γ := by
  change (x.left ≫ CommGroupScheme.hom N.genericIso.hom) ≫ pullback.fst N.group.toGrp.X.hom γ = _
  exact Category.assoc _ _ _

private theorem compIso_inv_projection {S Z T : Scheme.{u}}
    {X₀ X₁ X₂ X₃ Y : CommGroupScheme S}
    (i : Y ≅ X₃) (j : X₃ ≅ X₂) (e : X₂ ≅ X₁) (l : X₁ ≅ X₀)
    {q : X₁ ⟶ X₂} (he : e.inv = q)
    {p : Y.X.left ⟶ T} {d : X₃.X.left ⟶ Z} {f : X₀.X.left ⟶ Z} {g : Z ⟶ T}
    (hm : CommGroupScheme.hom i.inv ≫ p = d ≫ g)
    (hc : CommGroupScheme.hom l.inv ≫ CommGroupScheme.hom q ≫
      CommGroupScheme.hom j.inv ≫ d = f) :
    CommGroupScheme.hom (i ≪≫ j ≪≫ e ≪≫ l).inv ≫ p = f ≫ g := by
  have h := congrArg (fun h => h ≫ g) hc
  simpa only [Iso.trans_inv, CommGroupScheme.hom_comp, Category.assoc, he, hm] using h

private theorem commBaseChangeEqIso_symm_inv {S S' : Scheme.{u}} {c d : S' ⟶ S}
    (h : c = d) (G : CommGroupScheme S) :
    (GeometricSemiabelianDescent.commBaseChangeEqIso h.symm G).inv =
      (GeometricSemiabelianDescent.commBaseChangeEqIso h G).hom := by
  subst d
  rfl

set_option maxHeartbeats 32000 in
private theorem baseChangeGenericProjection
    {R F R' F' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing R'] [Field F'] [Algebra R' F'] [Algebra F F'] [Algebra R R']
    [Algebra R F'] [IsScalarTower R R' F'] [IsScalarTower R F F']
    {B : AbelianScheme (Spec (.of F))} (N : NeronModel R F B) :
    CommGroupScheme.hom
        (((CommGroupScheme.baseChange (Spec.algebraMap F F')).mapIso N.genericIso ≪≫
          (GeometricSemiabelianDescent.commBaseChangeCompIso
            (NeronModelInfra.specGenericFibreInclusion R F) (Spec.algebraMap F F') N.group).symm ≪≫
          GeometricSemiabelianDescent.commBaseChangeEqIso (genericSquare R F R' F').symm N.group ≪≫
          GeometricSemiabelianDescent.commBaseChangeCompIso (Spec.algebraMap R R')
            (NeronModelInfra.specGenericFibreInclusion R' F') N.group).inv) ≫
        pullback.fst B.X.hom (Spec.algebraMap F F') =
      genericComparison R' F' N ≫ CommGroupScheme.hom N.genericIso.inv :=
  compIso_inv_projection _ _ _ _
    (commBaseChangeEqIso_symm_inv (genericSquare R F R' F') N.group)
    (baseChange_map_genericIso_inv_fst (L' := F') (N := N))
    (baseChangeIsoChain_fst (W₁ := R') (L' := F') N)

set_option maxHeartbeats 30000 in
private theorem inertiaFixedFieldGenericProjection (N : NeronModel V K A) :
    CommGroupScheme.hom (Nₑ[N]).genericIso.inv ≫ pullback.fst A.X.hom (Spec.algebraMap K E) =
      genericComparison W E N ≫ CommGroupScheme.hom N.genericIso.inv :=
  baseChangeGenericProjection (R' := W) (F' := E) N

set_option maxHeartbeats 65000 in
/-- Reading geometric generic points of the strict model over the original generic fibre
agrees with restricting the original model's points over the integers of the inertia fixed field. -/
theorem inertiaFixedFieldRestrictionOfPoints_apply (N : NeronModel V K A)
    (x : Over.mk (𝟙 (Spec (.of W))) ⟶ (Nₑ[N]).group.toGrp.X) :
    inertiaFixedFieldRestrictionOfPoints K Ω N (inertiaFixedFieldIntegralPointsEquiv K Ω N x) =
      baseChangePointsEquiv (Spec.algebraMap K E) A.toGrp (Over.mk t)
        ((Nₑ[N]).geometricPointsHom t x) := by
  apply (genericPointsComparison K Ω N).injective
  apply Over.OverMorphism.ext
  rw [show (genericPointsComparison K Ω N)
      (inertiaFixedFieldRestrictionOfPoints K Ω N (inertiaFixedFieldIntegralPointsEquiv K Ω N x)) =
    precompPoints (Over.homMk ι (inertiaFixedFieldGeometricGenericPoint_comp K Ω))
      N.group.toGrp (inertiaFixedFieldIntegralPointsEquiv K Ω N x) from MulEquiv.apply_symm_apply _ _]
  rw [genericPointsComparison_left]
  let p : (Nₑ[N]).group.toGrp.X.left ⟶ N.group.toGrp.X.left :=
    pullback.fst N.group.toGrp.X.hom β
  let pK : ((CommGroupScheme.baseChange γ).obj N.group).X.left ⟶ N.group.X.left :=
    pullback.fst N.group.X.hom γ
  let pE : ((CommGroupScheme.baseChange γₑ).obj (Nₑ[N]).group).X.left ⟶ (Nₑ[N]).group.X.left :=
    pullback.fst (Nₑ[N]).group.X.hom γₑ
  let pA : ((AbelianScheme.baseChange (Spec.algebraMap K E)).obj A).X.left ⟶ A.X.left :=
    pullback.fst A.X.hom (Spec.algebraMap K E)
  let y : Over.mk (𝟙 (Spec (.of E))) ⟶ ((CommGroupScheme.baseChange γₑ).obj (Nₑ[N]).group).X :=
    (baseChangePointsEquiv γₑ (Nₑ[N]).group.toGrp (Over.mk (𝟙 _))).symm
      (NeronModel.genericBase ≫ x)
  have hx : (inertiaFixedFieldIntegralPointsEquiv K Ω N x).left = x.left ≫ p :=
    baseChangeSectionPointsEquiv_left β N.group.toGrp x
  have hy : y.left ≫ pE = γₑ ≫ x.left :=
    baseChangePointsEquiv_symm_left_fst γₑ (Nₑ[N]).group.toGrp (Over.mk (𝟙 _))
      (NeronModel.genericBase ≫ x)
  have hproj : CommGroupScheme.hom (Nₑ[N]).genericIso.inv ≫ pA ≫
        CommGroupScheme.hom N.genericIso.hom ≫ pK = pE ≫ p := by
    let c : ((CommGroupScheme.baseChange γₑ).obj (Nₑ[N]).group).X.left ⟶
        ((CommGroupScheme.baseChange γ).obj N.group).X.left := genericComparison W E N
    have h₀ : CommGroupScheme.hom (Nₑ[N]).genericIso.inv ≫ pA =
        c ≫ CommGroupScheme.hom N.genericIso.inv :=
      inertiaFixedFieldGenericProjection K Ω N
    have h₁ : c ≫ pK = pE ≫ p := genericComparison_fst (W₁ := W) (L' := E) N
    rw [← Category.assoc, h₀, Category.assoc]
    have h : CommGroupScheme.hom N.genericIso.inv ≫ CommGroupScheme.hom N.genericIso.hom =
        𝟙 _ := by rw [← CommGroupScheme.hom_comp, Iso.inv_hom_id, CommGroupScheme.hom_id]
    rw [← Category.assoc (CommGroupScheme.hom N.genericIso.inv), h, Category.id_comp]
    exact h₁
  change inertiaFixedFieldGeometricGenericPoint K Ω ≫
      (inertiaFixedFieldIntegralPointsEquiv K Ω N x).left =
    ((t ≫ (y.left ≫ CommGroupScheme.hom (Nₑ[N]).genericIso.inv)) ≫ pA) ≫
      CommGroupScheme.hom N.genericIso.hom ≫ pK
  rw [hx]
  simp only [Category.assoc]
  rw [hproj, reassoc_of% hy]
  simp only [NeronModelInfra.specGenericFibreInclusion_eq, inertiaFixedFieldGeometricGenericPoint,
    Spec.algebraMap, Category.assoc]

local notation "θ" => inertiaFixedFieldGeometricResidueSpecIso K Ω

private def geometricSpecialTestComparison :
    Over.mk δ ≅ Over.mk (δₑ ≫ β) :=
  Over.isoMk θ (by
    change (θ).hom ≫ (δₑ ≫ β) = δ
    rw [← Category.assoc, inertiaFixedFieldGeometricResidueSpecIso_comp,
      inertiaFixedFieldGeometricSpecialPoint_comp])

/-- Read the points of the strict model's geometric special fibre as points of the
original model at the geometric special point of the original trait. -/
def inertiaFixedFieldSpecialPointsEquiv (N : NeronModel V K A) :
    (Over.mk (𝟙 _) ⟶ (Nₑ[N]).geometricSpecialFibre.toGrp.X) ≃* (Over.mk δ ⟶ N.group.toGrp.X) :=
  ((baseChangeSectionPointsEquiv δₑ (Nₑ[N]).group.toGrp).trans
    (baseChangePointsEquiv β N.group.toGrp (Over.mk δₑ))).trans
    (precomposePointsIso (geometricSpecialTestComparison K Ω) N.group.toGrp)

/-- Reduction of a section of the strict model is reduction along the geometric residue
projection when its source and target are read as points of the original model. -/
theorem inertiaFixedFieldReductionOfPoints_apply (N : NeronModel V K A)
    (x : Over.mk (𝟙 (Spec (.of W))) ⟶ (Nₑ[N]).group.toGrp.X) :
    inertiaFixedFieldReductionOfPoints K Ω N.group (inertiaFixedFieldIntegralPointsEquiv K Ω N x) =
      inertiaFixedFieldSpecialPointsEquiv K Ω N ((Nₑ[N]).specialPointsHom x) := by
  apply Over.OverMorphism.ext
  simp only [inertiaFixedFieldReductionOfPoints, precompPoints_apply, Over.comp_left,
    Over.homMk_left]
  let p : (Nₑ[N]).group.toGrp.X.left ⟶ N.group.toGrp.X.left :=
    pullback.fst N.group.toGrp.X.hom β
  change inertiaFixedFieldGeometricSpecialPoint K Ω ≫
      (inertiaFixedFieldIntegralPointsEquiv K Ω N x).left =
    (θ).hom ≫ (baseChangeSectionPointsEquiv δₑ (Nₑ[N]).group.toGrp
      ((Nₑ[N]).specialPointsHom x)).left ≫ p
  have hx : (inertiaFixedFieldIntegralPointsEquiv K Ω N x).left = x.left ≫ p :=
    baseChangeSectionPointsEquiv_left β N.group.toGrp x
  have hy : (baseChangeSectionPointsEquiv δₑ (Nₑ[N]).group.toGrp
      ((Nₑ[N]).specialPointsHom x)).left = δₑ ≫ x.left :=
    (baseChangeSectionPointsEquiv_left δₑ (Nₑ[N]).group.toGrp ((Nₑ[N]).specialPointsHom x)).trans
      (baseChangePointsEquiv_symm_left_fst δₑ (Nₑ[N]).group.toGrp (Over.mk (𝟙 _))
        (NeronModel.specialBase W ≫ x))
  rw [hx, hy]
  rw [← inertiaFixedFieldGeometricResidueSpecIso_comp K Ω]
  simp only [geometricSpecialPoint, Category.assoc]

end PointComparison

end Langlands.AbelianScheme.NeronBaseChange
