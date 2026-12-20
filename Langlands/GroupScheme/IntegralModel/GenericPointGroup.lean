import Langlands.GroupScheme.IntegralModel.GenericCoordinates
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.Torus.CentralExtensionHopfSpec

/-! # The generic point comparison of an integral model is multiplicative -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open AlgebraicGeometry.PointTopology

section BaseChange

variable {C D A : Type u} [CommRing C] [CommRing D] [Algebra C D] [CommRing A] [Algebra C A]
  [Algebra D A] [IsScalarTower C D A] (H : GroupScheme (Spec (CommRingCat.of C)))

/-- A point of the base change of `H` with values in `A`, read as a point of `H`. -/
def forgetBaseChange
    (p : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A) :
    Lie.AffinePoints H A :=
  (ringPointBaseChangeEquiv C D A H.X).symm p

/-- Forgetting the base change of a point of a group scheme is multiplicative. -/
theorem forgetBaseChange_mul
    (p q : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A) :
    forgetBaseChange H (p * q) = forgetBaseChange H p * forgetBaseChange H q := by
  have h1 := map_mul (baseChangePointsEquiv (Spec.algebraMap C D) H (ringTest D A)) p q
  exact (congrArg (fun t => (ringTestRestrictScalarsIso C D A).inv ≫ t) h1).trans
    (MonObj.comp_mul _ _ _)

end BaseChange

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The projection from the generic fibre of a group scheme over `R`. -/
def genericProj (P : GroupScheme (Spec (CommRingCat.of R))) :
    ((GroupScheme.baseChange (Spec.algebraMap R K)).obj P).X.left ⟶ P.X.left :=
  pullback.fst P.X.hom (Spec.algebraMap R K)

omit [IsDomain R] [IsFractionRing R K] in
theorem baseChange_map_genericProj {P Q : GroupScheme (Spec (CommRingCat.of R))} (φ : P ⟶ Q) :
    ((GroupScheme.baseChange (Spec.algebraMap R K)).map φ).hom.hom.left ≫ genericProj Q =
      genericProj P ≫ φ.hom.hom.left := by
  change ((Over.pullback (Spec.algebraMap R K)).map φ.hom.hom).left ≫ _ = _
  simp only [genericProj, Over.pullback_map_left, pullback.lift_fst]
  rfl

variable {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
  (L : Type u) [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

theorem genericModelPointEquiv_eq_forget (r : G.affinePoints (CommAlgCat.of K L)) :
    (M.genericModelPointEquiv L r : Lie.AffinePoints M.group L) =
      forgetBaseChange M.group (r ≫ M.genericIso.inv.hom.hom) := by
  change (ringPointBaseChangeEquiv R K L M.group.X).symm (𝟙 _ ≫ r ≫ M.genericIso.inv.hom.hom) = _
  rw [Category.id_comp]
  rfl

/-- The generic point comparison as a multiplicative equivalence. -/
def genericPointMulEquiv :
    G.affinePoints (CommAlgCat.of K L) ≃* Lie.AffinePoints M.group L where
  toFun p := forgetBaseChange M.group (p ≫ M.genericIso.inv.hom.hom)
  invFun q := (M.genericModelPointEquiv L).symm q
  left_inv p := by
    change (M.genericModelPointEquiv L).symm
      (forgetBaseChange M.group (p ≫ M.genericIso.inv.hom.hom)) = p
    rw [← genericModelPointEquiv_eq_forget]
    exact (M.genericModelPointEquiv L).symm_apply_apply p
  right_inv q := by
    change forgetBaseChange M.group ((M.genericModelPointEquiv L).symm q ≫
      M.genericIso.inv.hom.hom) = q
    rw [← genericModelPointEquiv_eq_forget]
    exact (M.genericModelPointEquiv L).apply_symm_apply q
  map_mul' p q := by
    rw [Lie.mul_comp_hom, forgetBaseChange_mul]

theorem genericPointMulEquiv_apply (p : G.affinePoints (CommAlgCat.of K L)) :
    M.genericPointMulEquiv L p = M.genericModelPointEquiv L p :=
  (genericModelPointEquiv_eq_forget M L p).symm

theorem genericPointMulEquiv_left (p : G.affinePoints (CommAlgCat.of K L)) :
    (M.genericPointMulEquiv L p).left =
      p.left ≫ M.genericIso.inv.hom.hom.left ≫ genericProj M.group := by
  rw [genericPointMulEquiv_apply]
  exact (M.genericModelPointEquiv_left L p).trans (Category.assoc _ _ _)

/-- The generic point comparison is natural for homomorphisms of models. -/
theorem genericPointMulEquiv_naturality {H : GroupScheme (Spec (CommRingCat.of K))}
    {N : IntegralModel R K H} {f : G ⟶ H} (φ : M.Hom N f)
    (p : G.affinePoints (CommAlgCat.of K L)) :
    N.genericPointMulEquiv L (G.affinePointsTarget f (CommAlgCat.of K L) p) =
      M.genericPointMulEquiv L p ≫ φ.hom.hom.hom := by
  let b := Spec.algebraMap R K
  have hcomm : f.hom.hom.left ≫ N.genericIso.inv.hom.hom.left =
      M.genericIso.inv.hom.hom.left ≫
        ((GroupScheme.baseChange b).map φ.hom).hom.hom.left := by
    have h := φ.generic_comm
    have h' : f ≫ N.genericIso.inv =
        M.genericIso.inv ≫ (GroupScheme.baseChange b).map φ.hom := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h'' := congrArg (fun g => g.hom.hom.left) h'
    simpa only [Grp.comp_hom_hom, Over.comp_left] using h''
  apply Over.OverMorphism.ext
  rw [genericPointMulEquiv_left, affinePointsTarget_apply, Over.comp_left, Category.assoc,
    reassoc_of% hcomm, baseChange_map_genericProj, Over.comp_left,
    genericPointMulEquiv_left]
  rfl

/-- The generic point comparison is natural for extensions of the coefficient algebra. -/
theorem genericPointMulEquiv_affinePointMap {L' : Type u} [CommRing L'] [Algebra K L']
    [Algebra R L'] [IsScalarTower R K L'] (g : L →ₐ[K] L')
    (p : G.affinePoints (CommAlgCat.of K L)) :
    M.genericPointMulEquiv L' (G.affinePointMap (CommAlgCat.ofHom g) p) =
      Lie.affineMap M.group (g.restrictScalars R) (M.genericPointMulEquiv L p) := by
  apply RingPoint.ext
  change (M.genericPointMulEquiv L' (G.affinePointMap (CommAlgCat.ofHom g) p)).left =
    ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (g.restrictScalars R)).op).left ≫
      (M.genericPointMulEquiv L p).left
  rw [genericPointMulEquiv_left, affinePointMap_apply, Over.comp_left,
    genericPointMulEquiv_left]
  rfl

end Langlands.GroupScheme.IntegralModel

namespace Langlands.GroupScheme.Lie

/-- Extension of coefficients commutes with homomorphisms of group schemes. -/
theorem affineMap_comp_grpHom {R : CommRingCat.{u}} {H H' : GroupScheme (Spec R)} (φ : H ⟶ H')
    {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (p : AffinePoints H A) : affineMap H' f (p ≫ φ.hom.hom) = affineMap H f p ≫ φ.hom.hom := by
  simp only [affineMap_apply, Category.assoc]

/-- The coordinate restriction along a closed subgroup of affine group schemes is surjective. -/
theorem restrictionMap_surjective {R : CommRingCat.{u}} {H C : GroupScheme (Spec R)}
    [IsAffineHom H.X.hom] [IsAffineHom C.X.hom] (c : C ⟶ H)
    (hc : IsClosedImmersion c.hom.hom.left) : Function.Surjective (restrictionMap c) := by
  have hspec := congrArg Over.Hom.left (restrictionMap_spec c)
  rw [Over.comp_left, Over.comp_left] at hspec
  have hleft : ((algSpec R).map (CommAlgCat.ofHom (restrictionMap c)).op).left =
      (coordinateIso C).hom.left ≫ c.hom.hom.left ≫ (coordinateIso H).inv.left := by
    rw [← Category.assoc, ← hspec, Category.assoc, ← Over.comp_left, Iso.hom_inv_id,
      Over.id_left, Category.comp_id]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (restrictionMap c).toRingHom)) := by
    change IsClosedImmersion ((algSpec R).map (CommAlgCat.ofHom (restrictionMap c)).op).left
    rw [hleft]
    infer_instance
  exact CentralExtensionHopfSpec.surjective_of_isClosedImmersion
    (CommRingCat.ofHom (restrictionMap c).toRingHom)

/-- A point with values in `A` of an affine group scheme `H` whose image along an injective map
`A → B` factors through a closed subgroup `C` already factors through `C`. -/
theorem exists_comp_eq_of_affineMap {R : CommRingCat.{u}} {H C : GroupScheme (Spec R)}
    [IsAffineHom H.X.hom] [IsAffineHom C.X.hom] (c : C ⟶ H)
    (hc : IsClosedImmersion c.hom.hom.left) {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (θ : A →ₐ[R] B) (hθ : Function.Injective θ)
    (y : AffinePoints H A) (z : AffinePoints C B) (h : z ≫ c.hom.hom = affineMap H θ y) :
    ∃ y' : AffinePoints C A, y' ≫ c.hom.hom = y := by
  have hsurj := restrictionMap_surjective c hc
  let φ := restrictionMap c
  have hcoord : (pointCoordinates C z).comp φ = θ.comp (pointCoordinates H y) := by
    rw [← pointCoordinates_comp_hom, h, pointCoordinates_naturality]
  have hker : ∀ a ∈ RingHom.ker φ, pointCoordinates H y a = 0 := by
    intro a ha
    apply hθ
    rw [map_zero]
    have h1 := DFunLike.congr_fun hcoord a
    change pointCoordinates C z (φ a) = θ (pointCoordinates H y a) at h1
    rw [← h1, RingHom.mem_ker.mp ha, map_zero]
  let p' : coordinateAlgebra C →ₐ[R] A :=
    (Ideal.Quotient.liftₐ (RingHom.ker φ) (pointCoordinates H y) hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom
  refine ⟨(pointCoordinates C).symm p', ?_⟩
  apply (pointCoordinates H).injective
  rw [pointCoordinates_comp_hom, Equiv.apply_symm_apply]
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.liftₐ (RingHom.ker φ) (pointCoordinates H y) hker
    ((Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (φ a)) = _
  have h2 : (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (φ a) =
      Ideal.Quotient.mk (RingHom.ker φ) a := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  rw [h2]
  rfl

end Langlands.GroupScheme.Lie
