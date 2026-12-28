import Langlands.Ngo.Hitchin.DiscCentreChart
import Langlands.Ngo.Hitchin.TameSheetLoop

/-! # The central term in the tame sheet comparison -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Loop
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local MarkedModification RegularTorusFrame
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

attribute [local instance] NeutralKernel.Support.Disc.smoothModel
  NeutralKernel.Support.Disc.affineModel

/-- The disc property gives representatives of every rational component with the
prescribed constant loop character on any regular sheet over the punctured disc. -/
def TameSheetCentreStatement : Prop :=
  ∀ {B : Scheme.{u}} {X : Over B} {C T P : Over X.left}
    {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
    {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
    (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X)
    {I : Type v} [Fintype I] {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
    {J₁ K : CommGroupScheme (family X (Over.mk s)).left}
    (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J₁)
    (U : PowerCoordinates J₁ K I) (b : Module.Basis I ℤ R.Y)
    (κ : centralizer X J a ⟶ K)
    [IsAlgClosed k] [IsFinite P.hom] [Etale P.hom]
    [Smooth (centralizer X J a).X.hom] [IsAffineHom (centralizer X J a).X.hom]
    {D : NeutralKernel.Support (X := Over.mk (projection X (Over.mk s))) (centralizer X J a)}
    {v₀ : D.bad} (d : D.Disc v₀) {F : Type u} [Field F]
    [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
    (_ : H.HasDiscCentre R) (_ : E.IsChartMap (R := R.datum) ν U b H κ)
    (_ : Set.range (Spec.algebraMap (PowerSeries k) F ≫ d.p) ⊆
      (regularOpen X rs a : Set (family X (Over.mk s)).left))
    (l : Over.mk (Spec.algebraMap (PowerSeries k) F ≫ d.p) ⟶
      Over.mk (ν ≫ (splitCameralCover X P π a).hom))
    (f : Over.mk (Spec.algebraMap (PowerSeries k) F ≫ d.p) ⟶ d.overlap)
    (_ : f ≫ d.toDisc = Over.homMk (Spec.algebraMap (PowerSeries k) F) rfl)
    (g : R.datum.weylGroup) (σ : F ≃ₐ[LaurentSeries k] F),
    letI := discResidue k
    ∃ sec : (Multiplicative (R.X ⧸ Q R) →* kˣ) → rationalPoints (d.model (centralizer X J a)),
      Function.Surjective (reductionComponent k (d.model (centralizer X J a)) ∘ sec) ∧
      ∀ ψ, d.loopCharacter E U b R.datum l f (Scheme.ΓSpecIso (.of F)).hom.hom κ
        (sectionLoop (d.model (centralizer X J a)) (sec ψ)) = (tameCentre R g σ ψ).val

end Langlands.Ngo.Hitchin
