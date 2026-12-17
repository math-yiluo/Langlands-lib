import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.OrdinaryVariation
import Langlands.Ngo.LieOrbital

/-! # Torus cohomology and the coefficients of the rational Levi classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme
open RationalLie StableOrbit LocalDuality
open scoped CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
  (x : Space M) {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ M)
  (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)

/-- The representing map identifies the torus points with the adjoint stabilizer. -/
def centralizerPoints : affinePoints T.toGrp (CommAlgCat.of F K) →*
    isotropy (Points K M) (extend K M x) :=
  let f : affinePoints T.toGrp (CommAlgCat.of F K) →* Points K M :=
    ((yonedaGrp.map j).app (op ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))))).hom
  f.codRestrict _ (fun t => by
    apply (Lie.mem_elementCentralizer_adjoint_iff (A := K) M x.toMul (f t)).mp
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)

/-- Read geometric stabilizer elements in the centralizer itself. -/
def centralizerEquiv : isotropy (Points K M) (extend K M x) ≃*
    affinePoints T.toGrp (CommAlgCat.of F K) :=
  (MulEquiv.ofBijective (centralizerPoints K M x j hj) (by
    constructor
    · let _ := hj.1
      exact fun a b h => (cancel_mono j.hom.hom).mp (congrArg Subtype.val h)
    · intro y
      have h := (Lie.mem_elementCentralizer_adjoint_iff (A := K) M x.toMul y.val).mpr y.property
      rw [← hj.2] at h
      obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp h
      exact ⟨t, Subtype.ext ht⟩)).symm

theorem centralizerEquiv_smul (σ : K ≃ₐ[F] K) (a : isotropy (Points K M) (extend K M x)) :
    centralizerEquiv K M x j hj (σ • a) = σ • centralizerEquiv K M x j hj a := by
  let e := centralizerEquiv K M x j hj
  have h (t : affinePoints T.toGrp (CommAlgCat.of F K)) :
      e.symm (σ • t) = σ • e.symm t := by
    apply Subtype.ext
    exact Category.assoc ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) t j.hom.hom
  apply e.symm.injective
  change e.symm (e (σ • a)) = e.symm (σ • e a)
  rw [h, e.symm_apply_apply, e.symm_apply_apply]

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [Algebra.IsAlgebraic F K]
  (A : LieClassPoints (Points K M) (extend K M x))

/-- The positive class of the transporter, in the actual torus cohomology. -/
def classInvariant (c : RationalClasses (Points K M) (extend K M x)) : TorusH1 F K T :=
  mapContinuousH1 (centralizerEquiv K M x j hj).toMonoidHom (centralizerEquiv_smul K M x j hj)
    (invariant _ _ (GaloisPoint.conjugate_isLocallyConstant F K M) (A.repr c))

/-- Positive evaluation of the cocharacter class on the fixed dual parameter. -/
def classWeight (d : TorusH1 F K T ≃* TorusClasses F K T) (κ : fixedDual (torusAction F K T))
    (c : RationalClasses (Points K M) (extend K M x)) : ℂ :=
  transporterWeight (GaloisPoint.conjugate_isLocallyConstant F K M)
    (centralizerEquiv K M x j hj) (centralizerEquiv_smul K M x j hj) d κ (A.repr c)

theorem classWeight_eq (d : TorusH1 F K T ≃* TorusClasses F K T) (κ : fixedDual (torusAction F K T))
    (c : RationalClasses (Points K M) (extend K M x)) :
    classWeight K M x j hj A d κ c =
      (torsionRestriction (torusAction F K T) κ (d (classInvariant K M x j hj A c)) : ℂ) := rfl

/-- The cohomological class separates rational classes independently of the
transporters chosen. When local duality holds they form a finite family, with
weights specified by the evaluation cup. -/
def WeightStatement {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (x : Space M) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T.toGrp ⟶ M) (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j) : Prop :=
  (∀ (A B : LieClassPoints (Points K M) (extend K M x))
    (c c' : RationalClasses (Points K M) (extend K M x)),
    classInvariant K M x j hj A c = classInvariant K M x j hj B c' ↔ c = c') ∧
  (TorusDualityAt F K T → Finite (RationalClasses (Points K M) (extend K M x)) ∧
    ∃ d, IsTorusClassMap F K T d ∧
      ∀ (A B : LieClassPoints (Points K M) (extend K M x)) (κ : fixedDual (torusAction F K T))
        (c : RationalClasses (Points K M) (extend K M x)) (v : ℂˣ),
        classWeight K M x j hj A d κ c = (v : ℂ) ↔
          HasTorusValue F K T κ (classInvariant K M x j hj B c) v)

end Langlands.Endoscopy.Weighted.GeometricLie
