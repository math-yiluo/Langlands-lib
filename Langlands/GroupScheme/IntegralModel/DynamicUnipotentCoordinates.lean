import Langlands.GroupScheme.IntegralModel.DynamicUnipotent
import Langlands.GroupScheme.Dynamic.UnipotentPolynomialCoordinates
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.UnipotentPrimitiveCoordinate
import Langlands.GroupScheme.Dynamic.UnipotentGradedTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.GroupScheme.LocalUnramifiedIntegralCocycle
import Langlands.GroupScheme.Lie.PolynomialKernelCoordinates
import Langlands.Geometry.Building.KPMoyPrasadRootLattice
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Polynomial coordinates on the rational points of a dynamic unipotent subgroup -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Topology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison

namespace Corepresented

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat).CorepresentableBy B)

/-- The coordinates of a point of a corepresented affine group over an `R`-algebra `S`: the
`R`-algebra map `B → S` classifying it. -/
def modelCoordEquiv (S : Type u) [CommRing S] [Algebra R S] :
    ((algSpec R).obj (op (CommAlgCat.of R S)) ⟶ (groupScheme F e).X) ≃ (B →ₐ[R] S) where
  toFun x := (algSpec.fullyFaithful.preimage x).unop.hom
  invFun f := (algSpec R).map (CommAlgCat.ofHom f).op
  left_inv x := by simp
  right_inv f := by simp

theorem modelCoordEquiv_eq_coord (S : Type u) [CommRing S] [Algebra R S]
    (x : (algSpec R).obj (op (CommAlgCat.of R S)) ⟶ (groupScheme F e).X) :
    modelCoordEquiv e S x = (e.homEquiv.symm (affinePointsEquiv F e _ x)).hom := by
  rw [affinePointsEquiv_apply, Equiv.symm_apply_apply]
  rfl

/-- The value of the global section corresponding to `b` at a point is the point's coordinate
at `b`. -/
theorem modelCoordEquiv_apply (S : Type u) [CommRing S] [Algebra R S]
    (x : (algSpec R).obj (op (CommAlgCat.of R S)) ⟶ (groupScheme F e).X) (b : B) :
    (x.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b) = modelCoordEquiv e S x b := by
  obtain ⟨f, rfl⟩ : ∃ f, (modelCoordEquiv e S).symm f = x :=
    ⟨_, (modelCoordEquiv e S).symm_apply_apply x⟩
  rw [Equiv.apply_symm_apply]
  change ((Spec.map (CommRingCat.ofHom f.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom) ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b) = _
  rw [Scheme.ΓSpecIso_naturality]
  simp

end Corepresented

namespace IntegralModel.DynamicUnipotent

open DynamicSmoothRing DynamicSmooth

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F G)

local instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

variable (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

/-- The coordinate algebra `B ⧸ J` of the integral dynamic unipotent subgroup `U_M(χ)`. -/
abbrev coordAlgebra : CommAlgCat.{u} (CommRingCat.of ↥𝒪[F]) :=
  Corepresented.quotientAlgebra
    (Corepresented.unipotentIdeal (Dynamic.Affine.cocharacter χ))

variable [Smooth M.group.X.hom]

/-- The coordinate algebra of a smooth affine integral model is smooth. -/
theorem smooth_coordinates :
    Algebra.Smooth (CommRingCat.of ↥𝒪[F]) (AffineCoordinates.algebra M.group) :=
  (smooth_algSpec_iff (AffineCoordinates.algebra M.group)).1
    (smooth_of_over_iso ((Grp.forget _).mapIso (AffineCoordinates.groupSchemeIso M.group))
      (inferInstance : Smooth M.group.X.hom))

/-- Homogeneous polynomial coordinates on `U_M(χ)` exist over `𝒪`. -/
theorem exists_coordinates [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → coordAlgebra M χ), (∀ i, 0 < d i) ∧
      (∀ i, y i ∈ CommutativeAlgebra.GradedLine.homog
        (Corepresented.isGrading_unipCoaction (Dynamic.Affine.cocharacter χ)) (d i)) ∧
      Function.Bijective (MvPolynomial.aeval y :
        MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F]) →ₐ[CommRingCat.of ↥𝒪[F]] coordAlgebra M χ) := by
  have := smooth_coordinates M
  have : IsDomain (CommRingCat.of ↥𝒪[F]) := inferInstanceAs (IsDomain ↥𝒪[F])
  have : IsNoetherianRing (CommRingCat.of ↥𝒪[F]) := inferInstanceAs (IsNoetherianRing ↥𝒪[F])
  have : IsLocalRing (CommRingCat.of ↥𝒪[F]) := inferInstanceAs (IsLocalRing ↥𝒪[F])
  exact Corepresented.exists_homogeneous_unipotent_coordinates (Dynamic.Affine.cocharacter χ)

private theorem affine_coordinate_value {R : Type u} [CommRing R] (L : Type u) [CommRing L]
    [Algebra R L] (X : Over (Spec (CommRingCat.of R))) [IsAffine X.left]
    (p : RingPoint R X L) (a : AffineCoordinateRing R X) :
    affineSchemePointEquiv R X L p a =
      (p.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom a := by
  have h : Spec.preimage (p.left ≫ X.left.isoSpec.hom) =
      p.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, ← Scheme.isoSpec_Spec_hom]
    exact (Scheme.isoSpec_hom_naturality p.left).symm
  exact congrArg (fun f => f.hom a) h

variable [IsAffine G.X.left]

omit [ValuativeRel F] [Smooth M.group.X.hom] in
/-- The chosen representative of a dynamic unipotent subgroup of an affine group is affine. -/
theorem isAffine_unipotentScheme
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    IsAffine (Dynamic.Affine.unipotentScheme ν).X.left :=
  have : IsClosedImmersion (Dynamic.Affine.unipotentHom ν).hom.hom.left :=
    Dynamic.Affine.isClosedSubgroup_unipotentHom ν
  isAffine_of_isAffineHom (Dynamic.Affine.unipotentHom ν).hom.hom.left

attribute [local instance] isAffine_unipotentScheme

/-- The integral model `U_M(χ)` of the generic dynamic unipotent subgroup `U_G(λ)`,
`λ = M.genericCocharacter χ`. -/
abbrev unipotentModel :
    IntegralModel ↥𝒪[F] F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) :=
  model M χ (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
    (Dynamic.Affine.isClosedSubgroup_unipotentHom _) (range_unipotentHom_genericCocharacter M χ)

/-- The model coordinate of a rational point of `U_G(λ)`, evaluated on an element of the
coordinate algebra, is the value of the corresponding global section. -/
theorem coordinateAlgHom_ΓSpecIso_inv
    (x : rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)))
    (b : coordAlgebra M χ) :
    (unipotentModel M χ).coordinateAlgHom x
        ((Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).inv b) =
      Corepresented.modelCoordEquiv
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ)) F
        ((unipotentModel M χ).genericModelPointEquiv F
          (rationalCoeffEquiv F _ x)) b := by
  change affineSchemePointEquiv _ _ F _ _ = _
  rw [affine_coordinate_value]
  exact Corepresented.modelCoordEquiv_apply _ F _ b

/-- A model coordinate of a rational point is the value of the restricted generic
coordinate. -/
theorem coordinateAlgHom_eq_rationalPointAlgebraHom
    (x : rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)))
    (a : AffineCoordinateRing ↥𝒪[F] (unipotentModel M χ).group.X) :
    (unipotentModel M χ).coordinateAlgHom x a =
      rationalPointAlgebraHom F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X x
        ((unipotentModel M χ).genericCoordinate a) := by
  rw [coordinateAlgHom_apply, rationalCoeffEquiv_eq]
  exact (affineSchemePointEquiv_apply_eq_evaluation _ _ _).symm

section Points

variable {n : ℕ} {y : Fin n → coordAlgebra M χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F]) →ₐ[CommRingCat.of ↥𝒪[F]] coordAlgebra M χ))

/-- The rational points of `U_G(λ)` in the polynomial coordinates `y` of its integral model:
a point is sent to the values of `y` at its model point. -/
def pointEquiv :
    rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) ≃ (Fin n → F) :=
  (rationalCoeffEquiv F _).toEquiv.trans
    (((unipotentModel M χ).genericModelPointEquiv F).trans
      ((Corepresented.modelCoordEquiv
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ)) F).trans (polynomialPointEquiv hy F)))

theorem pointEquiv_apply
    (x : rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) (j : Fin n) :
    pointEquiv M χ hy x j = (unipotentModel M χ).coordinateAlgHom x
      ((Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).inv (y j)) :=
  (coordinateAlgHom_ΓSpecIso_inv M χ x (y j)).symm

/-- Every model coordinate is a polynomial over `𝒪` in the coordinates `y`. -/
theorem coordinateAlgHom_eq_aeval
    (x : rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)))
    (q : MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F])) :
    (unipotentModel M χ).coordinateAlgHom x
        ((Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).inv (MvPolynomial.aeval y q)) =
      MvPolynomial.aeval (pointEquiv M χ hy x) q := by
  rw [coordinateAlgHom_ΓSpecIso_inv, MvPolynomial.comp_aeval_apply]
  rfl

/-- A rational point of `U_G(λ)` is integral for the model exactly when its coordinates are. -/
theorem mem_integralPoints_iff
    (x : rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :
    x ∈ (unipotentModel M χ).integralPoints ↔
      ∀ j, pointEquiv M χ hy x j ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  rw [(unipotentModel M χ).mem_integralPoints_iff_of_adjoin_eq_top
    (Algebra.adjoin_univ _ _)]
  constructor
  · intro h j
    rw [pointEquiv_apply]
    exact h _ (Set.mem_univ _)
  · intro h a _
    let f := Corepresented.modelCoordEquiv
      (Corepresented.UnipotentPrimitive.unipotentCorepresentation
        (Dynamic.Affine.cocharacter χ)) F
      ((unipotentModel M χ).genericModelPointEquiv F (rationalCoeffEquiv F _ x))
    have hle : Algebra.adjoin (CommRingCat.of ↥𝒪[F]) (Set.range y) ≤
        (Algebra.ofId (CommRingCat.of ↥𝒪[F]) F).range.comap f :=
      Algebra.adjoin_le (by
        rintro _ ⟨j, rfl⟩
        obtain ⟨r, hr⟩ := h j
        exact ⟨r, hr⟩)
    rw [Algebra.adjoin_range_eq_range_aeval, (AlgHom.range_eq_top _).2 hy.2] at hle
    obtain ⟨r, hr⟩ := hle (Algebra.mem_top :
      (Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).hom a ∈ ⊤)
    refine ⟨r, hr.trans ?_⟩
    have hx := coordinateAlgHom_ΓSpecIso_inv M χ x
      ((Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).hom a)
    rw [Iso.hom_inv_id_apply] at hx
    exact hx.symm

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [IsNonarchimedeanLocalField F] in
/-- The coordinates are continuous for the canonical topology on rational points. -/
theorem continuous_pointEquiv :
    letI : TopologicalSpace
        (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
      rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
    Continuous (pointEquiv M χ hy) := by
  let : TopologicalSpace
      (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
    rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
  refine continuous_pi fun j => ?_
  have h : (fun x => pointEquiv M χ hy x j) = fun x => (unipotentModel M χ).coordinateAlgHom x
      ((Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).inv (y j)) :=
    funext fun x => pointEquiv_apply M χ hy x j
  rw [h]
  exact (unipotentModel M χ).continuous_coordinateAlgHom_apply _

/-- The inverse of the coordinates is continuous: every regular function on `U_G(λ)` is a
polynomial over `F` in restricted model coordinates, which are polynomials in `y`. -/
theorem continuous_pointEquiv_symm :
    letI : TopologicalSpace
        (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
      rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
    Continuous (pointEquiv M χ hy).symm := by
  let : TopologicalSpace
      (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
    rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
  set X := (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
  have hemb : IsEmbedding (rationalPointEvaluation F X) :=
    isEmbedding_rationalPointEvaluation F X
  rw [hemb.continuous_iff, continuous_pi_iff]
  let T : Subalgebra F (AffineCoordinateRing F X) :=
    { carrier := {a | Continuous fun v =>
        rationalPointAlgebraHom F X ((pointEquiv M χ hy).symm v) a}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        exact ha.mul hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact ha.add hb
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes]
        exact continuous_const }
  have hT : Algebra.adjoin F (Set.range (unipotentModel M χ).genericCoordinate) ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨q, hq⟩ := hy.2 ((Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).hom a)
    have ha : a = (Scheme.ΓSpecIso (CommRingCat.of (coordAlgebra M χ))).inv
        (MvPolynomial.aeval y q) := by
      rw [hq, Iso.hom_inv_id_apply]
    have hv : ∀ v, rationalPointAlgebraHom F X ((pointEquiv M χ hy).symm v)
        ((unipotentModel M χ).genericCoordinate a) =
          MvPolynomial.eval v (MvPolynomial.map (algebraMap _ F) q) := by
      intro v
      rw [← coordinateAlgHom_eq_rationalPointAlgebraHom, ha, coordinateAlgHom_eq_aeval M χ hy,
        Equiv.apply_symm_apply, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    change Continuous fun v => rationalPointAlgebraHom F X ((pointEquiv M χ hy).symm v)
      ((unipotentModel M χ).genericCoordinate a)
    simp_rw [hv]
    exact MvPolynomial.continuous_eval _
  rw [(unipotentModel M χ).adjoin_range_genericCoordinate_eq_top] at hT
  intro a
  exact hT (Algebra.mem_top : a ∈ ⊤)

/-- The polynomial coordinates as a homeomorphism `U_G(λ)(F) ≃ₜ Fⁿ`. -/
def pointHomeomorph :
    letI : TopologicalSpace
        (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
      rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
    rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) ≃ₜ (Fin n → F) :=
  letI : TopologicalSpace
      (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
    rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
  { toEquiv := pointEquiv M χ hy
    continuous_toFun := continuous_pointEquiv M χ hy
    continuous_invFun := continuous_pointEquiv_symm M χ hy }

/-- **Polynomial coordinates on `U_G(λ)(F)`.** The points of the dynamic unipotent subgroup
functor in `G(F)`, with the subspace topology, are homeomorphic to `Fⁿ` through the polynomial
coordinates `y` of the integral model. -/
def subgroupCoordinates :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    (Fin n → F) ≃ₜ subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)) :=
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  letI : TopologicalSpace
      (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
    rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
  (pointHomeomorph M χ hy).symm.trans
    (rationalPointSubgroupHomeomorph F (Dynamic.unipotent (M.genericCocharacter χ))
      (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
      (Dynamic.Affine.isRepresentedBy_unipotentHom _)
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)).toHomeomorph

theorem subgroupCoordinates_apply_coe (v : Fin n → F) :
    (subgroupCoordinates M χ hy v : rationalPoints G) =
      rationalPoints.map (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
        ((pointEquiv M χ hy).symm v) :=
  rfl

/-- **Integral points in coordinates.** A point of `U_G(λ)(F)` lies in `M(𝒪)` exactly when all
its coordinates lie in `𝒪`. -/
theorem subgroupCoordinates_preimage_integralPoints :
    subgroupCoordinates M χ hy ⁻¹'
        {t | (t : rationalPoints G) ∈ M.integralPoints} =
      {v | ∀ j, v j ∈ Set.range (algebraMap ↥𝒪[F] F)} := by
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, subgroupCoordinates_apply_coe]
  have hv := mem_integralPoints_iff M χ hy ((pointEquiv M χ hy).symm v)
  simp only [Equiv.apply_symm_apply] at hv
  rw [← hv]
  constructor
  · exact (inclusion M χ _ _ _).mem_integralPoints_of_map_mem
      (isClosedSubgroup_inclusion M χ _ _ _)
  · exact (inclusion M χ _ _ _).map_mem_integralPoints

/-- The rational points of `U_G(λ)` are, as a group, the `F`-valued points of the integral
model. -/
def genericModelPointMulEquiv :
    rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) ≃*
      (unipotentModel M χ).group.affinePoints (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F) :=
  (rationalCoeffEquiv F _).trans ((unipotentModel M χ).modelPointEquiv F)

/-- The rational points of `U_G(λ)` are, as a group, the `F`-valued points of the corepresented
dynamic unipotent group of the integral model. -/
def modelPointMulEquiv :
    rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) ≃*
      (Corepresented.UnipotentPrimitive.unipotentFunctor (Dynamic.Affine.cocharacter χ)).obj
        (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F) :=
  (genericModelPointMulEquiv M χ).trans
    (Corepresented.affinePointsEquiv _
      (Corepresented.UnipotentPrimitive.unipotentCorepresentation
        (Dynamic.Affine.cocharacter χ)) (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F))

/-- **The group `U_G(λ)(F)` as points of the model.** The points of the dynamic unipotent
subgroup functor in `G(F)` are, as a group, the `F`-valued points of the corepresented dynamic
unipotent group of the integral model. -/
def subgroupMulEquiv :
    (Corepresented.UnipotentPrimitive.unipotentFunctor (Dynamic.Affine.cocharacter χ)).obj
        (CommAlgCat.of (CommRingCat.of ↥𝒪[F]) F) ≃*
      subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)) :=
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  letI : TopologicalSpace
      (rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) :=
    rationalPointTopology F (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X
  (modelPointMulEquiv M χ).symm.trans
    (rationalPointSubgroupHomeomorph F (Dynamic.unipotent (M.genericCocharacter χ))
      (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
      (Dynamic.Affine.isRepresentedBy_unipotentHom _)
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)).toMulEquiv

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The coordinates of a rational point of `U_G(λ)` are the values of `y` at the corresponding
point of the corepresented dynamic unipotent group of the model. -/
theorem pointEquiv_apply_eq_coord
    (x : rationalPoints (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ))) (j : Fin n) :
    pointEquiv M χ hy x j =
      Corepresented.coord
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ)) (modelPointMulEquiv M χ x) (y j) := by
  change Corepresented.modelCoordEquiv
    (Corepresented.UnipotentPrimitive.unipotentCorepresentation (Dynamic.Affine.cocharacter χ)) F
    ((unipotentModel M χ).genericModelPointEquiv F (rationalCoeffEquiv F _ x)) (y j) = _
  rw [Corepresented.modelCoordEquiv_eq_coord,
    ← IntegralModel.modelPointEquiv_eq_genericModelPointEquiv]
  rfl

/-- The coordinates of a point of `U_G(λ)(F)` are the values of `y` at the corresponding point
of the corepresented dynamic unipotent group of the model. -/
theorem subgroupCoordinates_symm_apply
    (h : subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))) (j : Fin n) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    (subgroupCoordinates M χ hy).symm h j =
      Corepresented.coord
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ)) ((subgroupMulEquiv M χ).symm h) (y j) :=
  pointEquiv_apply_eq_coord M χ hy _ j

end Points

section LieCoordinates

omit [Smooth M.group.X.hom] [IsAffine G.X.left] in
/-- The corepresented dynamic unipotent group of the model is affine over `𝒪`. -/
theorem isAffineHom_unipotentGroup :
    IsAffineHom (Corepresented.groupScheme
      (Corepresented.UnipotentPrimitive.unipotentFunctor (Dynamic.Affine.cocharacter χ))
      (Corepresented.UnipotentPrimitive.unipotentCorepresentation
        (Dynamic.Affine.cocharacter χ))).X.hom := by
  change IsAffineHom ((algSpec _).obj (op _)).hom
  rw [algSpec_obj_hom]
  exact isAffineHom_of_isAffine (X := Spec (CommRingCat.of (Corepresented.quotientAlgebra
    (Corepresented.unipotentIdeal (Dynamic.Affine.cocharacter χ))))) _

attribute [local instance] isAffineHom_unipotentGroup

variable {n : ℕ} {y : Fin n → coordAlgebra M χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F]) →ₐ[CommRingCat.of ↥𝒪[F]] coordAlgebra M χ))

/-- The Lie algebra of the model `U_M(χ)` over an `𝒪`-algebra `A` in the coordinates `y`: the
infinitesimal parts of `y` at a point of the Lie kernel. -/
abbrev modelLieCoordEquiv (A : Type u) [CommRing A] [Algebra (CommRingCat.of ↥𝒪[F]) A] :
    Additive (lieKernel (unipotentModel M χ).group A) ≃ₗ[A] (Fin n → A) :=
  Corepresented.lieKernelCoordEquiv
    (Corepresented.UnipotentPrimitive.unipotentCorepresentation (Dynamic.Affine.cocharacter χ))
    A hy

/-- The coordinates of a Lie kernel point of the model over `𝒪`, after change of coefficients
to `F`, are the images of its coordinates over `𝒪`. -/
theorem modelLieCoordEquiv_map (X : (unipotentModel M χ).LieModule) (j : Fin n) :
    modelLieCoordEquiv M χ hy F
        (lieKernelMapLinear (unipotentModel M χ).group (Algebra.ofId ↥𝒪[F] F) X) j =
      algebraMap ↥𝒪[F] F (modelLieCoordEquiv M χ hy (CommRingCat.of ↥𝒪[F]) X j) :=
  Corepresented.lieKernelCoordEquiv_map
    (Corepresented.UnipotentPrimitive.unipotentCorepresentation (Dynamic.Affine.cocharacter χ))
    (CommRingCat.of ↥𝒪[F]) hy (Algebra.ofId ↥𝒪[F] F) X j

/-- The generic Lie algebra of `U_M(χ)` in the coordinates `y`: a vector is sent to the Lie
kernel point of the model over `F` whose `y`-coordinates have these infinitesimal parts. -/
def genericLieCoordEquiv :
    (Fin n → F) ≃ₗ[F]
      GenericLie ↥𝒪[F] (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) :=
  (modelLieCoordEquiv M χ hy F).symm.trans (unipotentModel M χ).genericLieEquiv

set_option synthInstance.maxHeartbeats 400000 in
/-- A vector lies in the Lie lattice of `U_M(χ)` exactly when its coordinates are integral. -/
theorem genericLieCoordEquiv_mem_lieLattice_iff (v : Fin n → F) :
    genericLieCoordEquiv M χ hy v ∈ (unipotentModel M χ).lieLattice ↔
      ∀ j, v j ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  have key (X : (unipotentModel M χ).LieModule) :
      (unipotentModel M χ).lieMap X = genericLieCoordEquiv M χ hy v ↔
        (fun j => algebraMap ↥𝒪[F] F (modelLieCoordEquiv M χ hy (CommRingCat.of ↥𝒪[F]) X j)) =
          v := by
    have hmap : modelLieCoordEquiv M χ hy F
        (lieKernelMapLinear (unipotentModel M χ).group (Algebra.ofId ↥𝒪[F] F) X) =
          fun j => algebraMap ↥𝒪[F] F (modelLieCoordEquiv M χ hy (CommRingCat.of ↥𝒪[F]) X j) :=
      funext (modelLieCoordEquiv_map M χ hy X)
    rw [IntegralModel.lieMap_apply, genericLieCoordEquiv, LinearEquiv.trans_apply,
      (unipotentModel M χ).genericLieEquiv.injective.eq_iff, LinearEquiv.eq_symm_apply, hmap]
  rw [IntegralModel.mem_lieLattice]
  constructor
  · rintro ⟨X, hX⟩ j
    rw [← (key X).1 hX]
    exact ⟨_, rfl⟩
  · intro h
    choose w hw using h
    refine ⟨(modelLieCoordEquiv M χ hy (CommRingCat.of ↥𝒪[F])).symm w, (key _).2 ?_⟩
    funext j
    rw [LinearEquiv.apply_symm_apply]
    exact hw j

variable [IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]

/-- The Lie algebra of `U_G(λ)` in the coordinates `y`. -/
def lieSpaceEquiv :
    (Fin n → F) ≃ₗ[F]
      Additive (lieKernel (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)) F) :=
  (genericLieCoordEquiv M χ hy).trans (GenericLie.equiv ↥𝒪[F] _)

set_option synthInstance.maxHeartbeats 400000 in
/-- A vector lies in the Lie lattice of `U_M(χ)` exactly when its coordinates are integral. -/
theorem lieSpaceEquiv_mem_lieLattice_iff (v : Fin n → F) :
    (GenericLie.equiv ↥𝒪[F] _).symm (lieSpaceEquiv M χ hy v) ∈
        (unipotentModel M χ).lieLattice ↔
      ∀ j, v j ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  rw [lieSpaceEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact genericLieCoordEquiv_mem_lieLattice_iff M χ hy v

omit [Smooth M.group.X.hom] in
/-- The differential of the inclusion `U_G(λ) → G` is injective. -/
theorem targetMapLinear_unipotentHom_injective :
    Function.Injective
      (Lie.targetMapLinear (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) := by
  let : Mono (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)).hom.hom :=
    (Dynamic.Affine.isClosedSubgroup_unipotentHom _).mono_overHom
  exact Lie.targetMapLinear_injective _ F

/-- **Linear coordinates on `𝔲`.** The image of the differential of `U_G(λ) → G` is identified
with `Fⁿ` through the infinitesimal parts of the polynomial coordinates `y`. -/
def unipotentLieEquiv :
    (Fin n → F) ≃ₗ[F] LinearMap.range
      (Lie.targetMapLinear (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) :=
  (lieSpaceEquiv M χ hy).trans
    (LinearEquiv.ofInjective _ (targetMapLinear_unipotentHom_injective M χ))

theorem unipotentLieEquiv_apply_coe (v : Fin n → F) :
    (unipotentLieEquiv M χ hy v : Additive (lieKernel G F)) =
      Lie.targetMapLinear (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F
        (lieSpaceEquiv M χ hy v) := rfl

/-- **Integral points of `𝔲` in coordinates.** A vector of `𝔲` lies in the Lie lattice of the
model `M` exactly when all its coordinates lie in `𝒪`. -/
theorem unipotentLieEquiv_mem_lieLattice_iff (v : Fin n → F) :
    (GenericLie.equiv ↥𝒪[F] G).symm (unipotentLieEquiv M χ hy v : Additive (lieKernel G F)) ∈
        M.lieLattice ↔
      ∀ j, v j ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  rw [← lieSpaceEquiv_mem_lieLattice_iff M χ hy v]
  have : IsClosedImmersion (inclusion M χ (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
      (range_unipotentHom_genericCocharacter M χ)).hom.hom.hom.left :=
    isClosedSubgroup_inclusion M χ _ _ _
  have hmap := (inclusion M χ (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
      (range_unipotentHom_genericCocharacter M χ)).map_lieLattice_eq_inf
  have hN : (GenericLie.equiv ↥𝒪[F] G).symm
      (unipotentLieEquiv M χ hy v : Additive (lieKernel G F)) =
        GenericLie.map ↥𝒪[F] (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
          ((GenericLie.equiv ↥𝒪[F] _).symm (lieSpaceEquiv M χ hy v)) := rfl
  rw [hN]
  constructor
  · intro h
    have h' : GenericLie.map ↥𝒪[F] (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
        ((GenericLie.equiv ↥𝒪[F] _).symm (lieSpaceEquiv M χ hy v)) ∈
          (unipotentModel M χ).lieLattice.map
            (GenericLie.map ↥𝒪[F] (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))) := by
      rw [hmap]
      exact ⟨h, _, rfl⟩
    obtain ⟨W, hW, heq⟩ := h'
    have hinj := targetMapLinear_unipotentHom_injective M χ (F := F)
    rwa [← hinj heq]
  · intro h
    have h' := Submodule.mem_map_of_mem
      (f := GenericLie.map ↥𝒪[F] (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))) h
    rw [hmap] at h'
    exact h'.1

end LieCoordinates

end LocalField

end IntegralModel.DynamicUnipotent

end Langlands.GroupScheme
