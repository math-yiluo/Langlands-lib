import Langlands.Endoscopy.Rigid.Global.SchemeLocalization
import Langlands.Endoscopy.Rigid.InnerTwistClassificationIff
import Langlands.GroupScheme.IsomorphismSchemeBaseChange
import Langlands.GroupScheme.LocalGroupIsoRefinement

/-! # Completing an inner isomorphism

The inner discrepancy of a geometric isomorphism survives extension to a
completion, as required in Kaletha, *Global rigid inner forms*, §4.3.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GroupScheme GroupScheme.GaloisPointComparison
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Conjugation by `x` gives the discrepancy of `ψ` at `σ`. -/
def TwistDiscrepancy (ψ : LocalGroupIso G H (pointTest F K)) (σ : K ≃ₐ[F] K)
    (x : G.affinePoints (CommAlgCat.of F K)) : Prop :=
  ∀ g, (isoPoints ψ).symm (σ • isoPoints ψ (σ⁻¹ • g)) = x * g * x⁻¹

/-- The discrepancy equation on arbitrary tests over the geometric point. -/
theorem TwistDiscrepancy.onTest [IsAlgClosed K] [Smooth G.X.hom] [IsSeparated H.X.hom]
    {ψ : LocalGroupIso G H (pointTest F K)} {σ : K ≃ₐ[F] K} {x}
    (h : TwistDiscrepancy ψ σ x) {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ pointTest F K) (g : T ⟶ G.X) :
    ψ.toFun (a ≫ GaloisCocycle.arrow F K σ) g =
      ψ.toFun a ((a ≫ x) * g * (a ≫ x)⁻¹) := by
  let e : LocalGroupIso G H (pointTest F K) := {
    toFun := fun b => (MulAut.conj (b ≫ x)).trans (ψ.toFun b)
    naturality := by
      intro T T' t b y
      change ψ.toFun (t ≫ b) (((t ≫ b) ≫ x) * (t ≫ y) * ((t ≫ b) ≫ x)⁻¹) =
        t ≫ ψ.toFun b ((b ≫ x) * y * (b ≫ x)⁻¹)
      rw [← ψ.naturality, MonObj.comp_mul, MonObj.comp_mul]
      simp only [GrpObj.comp_inv, Category.assoc] }
  have he : ψ.refine (GaloisCocycle.arrow F K σ) = e := by
    apply localGroupIso_eq_of_isoPoints
    intro y
    change ψ.toFun (𝟙 _ ≫ GaloisCocycle.arrow F K σ) y =
      isoPoints ψ ((𝟙 _ ≫ x) * y * (𝟙 _ ≫ x)⁻¹)
    rw [Category.id_comp, Category.id_comp, localGroupIso_toFun_arrow, ← h y,
      MulEquiv.apply_symm_apply]
  exact congrArg (fun d : LocalGroupIso G H (pointTest F K) => d.toFun a g) he

variable [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

/-- The chosen geometric point at the completion, regarded over the global base. -/
def completionArrow : (Over.map (baseMap F (Completion v))).obj
    (pointTest (Completion v) (AlgebraicClosure (Completion v))) ⟶
    pointTest F (AlgebraicClosure F) :=
  (ringTestRestrictScalarsIso F (Completion v) (AlgebraicClosure (Completion v))).hom ≫
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (embedding ιF v)).op

/-- Commutativity of the decomposition square on spectra. -/
theorem completionArrow_galois (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) :
    (Over.map (baseMap F (Completion v))).map (GaloisCocycle.arrow _ _ σ) ≫
      completionArrow ιF v =
    completionArrow ιF v ≫ GaloisCocycle.arrow _ _ (decomp ιF v σ) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
    (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (embedding ιF v).toRingHom)) =
    (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (embedding ιF v).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (decomp ιF v σ).toAlgHom.toRingHom)
  rw [Category.id_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact (decompositionHom_apply (embedding ιF v) σ x).symm

/-- The coefficient extension on points is restriction along the same arrow. -/
theorem completionArrow_point (x : G.affinePoints (CommAlgCat.of F (AlgebraicClosure F))) :
    baseChangePointsEquiv (baseMap F (Completion v)) G
      (pointTest (Completion v) (AlgebraicClosure (Completion v)))
      (localizePoint ιF v G x) = completionArrow ιF v ≫ x := by
  have h := localizePoint_eq ιF v G x
  change (ringTestRestrictScalarsIso F (Completion v) (AlgebraicClosure (Completion v))).inv ≫
    baseChangePointsEquiv (baseMap F (Completion v)) G
      (pointTest (Completion v) (AlgebraicClosure (Completion v))) (localizePoint ιF v G x) = _ at h
  rw [Iso.inv_comp_eq] at h
  exact h

/-- Base change of `ψ` along the fixed embedding into the local algebraic closure. -/
def completedIso (ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))) :
    LocalGroupIso (baseChanged F (Completion v) G) (baseChanged F (Completion v) H)
      (pointTest (Completion v) (AlgebraicClosure (Completion v))) :=
  (ψ.refine (completionArrow ιF v)).baseChangeFamily (baseMap F (Completion v))

/-- The same conjugation formula holds for every local geometric point. -/
theorem TwistDiscrepancy.completed [Smooth G.X.hom] [IsSeparated H.X.hom]
    {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}
    (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) {x}
    (h : TwistDiscrepancy ψ (decomp ιF v σ) x) :
    TwistDiscrepancy (completedIso ιF v ψ) σ (localizePoint ιF v G x) := by
  intro g
  apply (isoPoints (completedIso ιF v ψ)).injective
  rw [MulEquiv.apply_symm_apply, ← localGroupIso_toFun_arrow]
  apply (baseChangePointsEquiv (baseMap F (Completion v)) H
    (pointTest (Completion v) (AlgebraicClosure (Completion v)))).injective
  let e := baseChangePointsEquiv (baseMap F (Completion v)) G
    (pointTest (Completion v) (AlgebraicClosure (Completion v)))
  unfold completedIso isoPoints
  rw [LocalGroupIso.baseChangeFamily_toFun, LocalGroupIso.baseChangeFamily_toFun,
    LocalGroupIso.refine_toFun, LocalGroupIso.refine_toFun, _root_.CategoryTheory.Functor.map_id,
    Category.id_comp, completionArrow_galois, map_mul e, map_mul e, map_inv e,
    completionArrow_point]
  exact h.onTest _ _

end Langlands.Endoscopy.Rigid.Global
