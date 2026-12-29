import Langlands.Ngo.Hitchin.TameSheetCentre.Sheet
import Langlands.Ngo.Hitchin.TameSheetCentre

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

namespace NeutralKernel.Support.Disc

private theorem disc_over {k : Type u} [Field k] {X : Over (Spec (.of k))}
    {H : CommGroupScheme X.left} {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀) :
    d.p ≫ X.hom = Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k)) := by
  have he : (family X (Over.mk (𝟙 (Spec (.of k))))).hom ≫ X.hom =
      projection X (Over.mk (𝟙 (Spec (.of k)))) := by
    change pullback.snd (𝟙 _) X.hom ≫ X.hom = pullback.fst _ _
    rw [← pullback.condition, Category.comp_id]
  rw [Disc.p, FormalDisc.toCurve, Category.assoc, he, d.d.over]

end NeutralKernel.Support.Disc

attribute [local instance] NeutralKernel.Support.Disc.smoothModel
  NeutralKernel.Support.Disc.affineModel

variable {B : Scheme.{u}} {X : Over B} {C T P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X)
  {I : Type v} [Fintype I] {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {J₁ K : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J₁)
  (U : PowerCoordinates J₁ K I) (b : Module.Basis I ℤ R.Y)
  (κ : centralizer X J a ⟶ K)

/-- The coordinate equations of a chart map identify its full character on this lift. -/
lemma UnitRestriction.chart_sheetCharacter (hκ : E.IsChartMap (R := R.datum) ν U b H κ)
    {V : Over (family X (Over.mk s)).left}
    (hr : Set.range V.hom ⊆ (regularOpen X rs a : Set (family X (Over.mk s)).left))
    (l : V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))
    (y : V ⟶ (centralizer X J a).X) :
    E.sheetCharacter U b R.datum l (y ≫ (CommGroupScheme.groupHom κ).hom.hom) =
      H.chart X a V (ofLift ν hr l) y := by
  apply dualBasis_hom_ext R.datum b
  intro i
  exact (dualBasisHom_coord R.datum b (fun j => E.sheetValue
    (sheet (A := V) (l := l.left) (Over.w l))
    ((y ≫ (CommGroupScheme.groupHom κ).hom.hom) ≫
      (CommGroupScheme.groupHom (U.proj j)).hom.hom)) i).trans (hκ hr l y i)

variable [IsAlgClosed k] [IsFinite P.hom] [Etale P.hom]
  [Smooth (centralizer X J a).X.hom] [IsAffineHom (centralizer X J a).X.hom]
  {D : NeutralKernel.Support (X := Over.mk (projection X (Over.mk s))) (centralizer X J a)}
  {v₀ : D.bad} (d : D.Disc v₀) {F : Type u} [Field F]
  [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]

local notation "t" => Spec.algebraMap (PowerSeries k) F

/-- The central sections on the specified disc with their full loop characters. -/
theorem tameSheetCentre (hc : H.HasDiscCentre R) (hκ : E.IsChartMap (R := R.datum) ν U b H κ)
    (hr : Set.range (t ≫ d.p) ⊆ (regularOpen X rs a : Set (family X (Over.mk s)).left))
    (l : Over.mk (t ≫ d.p) ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))
    (f : Over.mk (t ≫ d.p) ⟶ d.overlap)
    (hf : f ≫ d.toDisc = Over.homMk t rfl)
    (g : R.datum.weylGroup) (σ : F ≃ₐ[LaurentSeries k] F) :
    letI := discResidue k
    ∃ sec : (Multiplicative (R.X ⧸ Q R) →* kˣ) → rationalPoints (d.model (centralizer X J a)),
      Function.Surjective (reductionComponent k (d.model (centralizer X J a)) ∘ sec) ∧
      ∀ ψ, d.loopCharacter E U b R.datum l f (Scheme.ΓSpecIso (.of F)).hom.hom κ
        (sectionLoop (d.model (centralizer X J a)) (sec ψ)) = (tameCentre R g σ ψ).val := by
  let := discResidue k
  let r := ofLift (V := Over.mk (t ≫ d.p)) ν hr l
  have hs := H.sheetCentre R hc d.p d.disc_over r g σ
  obtain ⟨sec, hsec, he⟩ := hs
  refine ⟨sec, hsec, ?_⟩
  intro ψ
  let G := centralizer X J a
  change (Units.map (Scheme.ΓSpecIso (.of F)).hom.hom.toMonoidHom).comp
    (E.sheetCharacter U b R.datum l
      (f ≫ d.loopPoint G (sectionLoop (d.model G) (sec ψ)) ≫ (CommGroupScheme.groupHom κ).hom.hom)) = _
  rw [d.loopPoint_section, ← Category.assoc f, ← Category.assoc f, hf,
    E.chart_sheetCharacter R H ν U b κ hκ hr]
  exact he ψ

/-- Central representatives for a regular lift to a tame sheet. -/
theorem tameSheetCentreProof : TameSheetCentreStatement.{u,v,w} := by
  intro B X C T P rs π J k _ s a R H I _ Z ν J₁ K E U b κ _ _ _ _ _ D v₀ d F _ _ _ _
    hc hκ hr l f hf g σ
  exact tameSheetCentre R H ν E U b κ d hc hκ hr l f hf g σ

end Langlands.Ngo.Hitchin
