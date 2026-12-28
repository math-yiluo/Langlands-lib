import Langlands.Ngo.Hitchin.MarkedPicardSheets
import Langlands.Ngo.Hitchin.DiscSheet
import Langlands.Ngo.Hitchin.TameBranchExtension
import Langlands.Ngo.Hitchin.NeutralDivision
import Langlands.Ngo.Hitchin.TameSheetCentre

/-! # Tame sheet comparison from rotation of an integral branch -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] SplitComponent.noeth

/-- A clopen integral branch through the given point. The chosen generator of
    its stabilizer acts inversely to a generating rotation of the branch field. -/
def NeutralKernel.Support.Disc.HasRotatingBranch
    {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
    {H : CommGroupScheme X.left} {D : NeutralKernel.Support (X := X) H} {v₀ : D.bad}
    (d : D.Disc v₀) (p : Z ⟶ X) (y : Z.left)
    {G : Type v} [Group G] (τ : G →* Aut (Over.mk p.left)) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : Algebra (LaurentSeries k) F) (_ : Algebra (PowerSeries k) F)
    (_ : IsScalarTower (PowerSeries k) (LaurentSeries k) F) (_ : FiniteDimensional (LaurentSeries k) F)
    (c : Coordinates k F) (ζ : kˣ) (σ : F ≃ₐ[LaurentSeries k] F) (h : G),
    IsPrimitiveRoot (ζ : k) (Module.finrank (LaurentSeries k) F) ∧ IsGenerator c ζ σ ∧
    orderOf h = Module.finrank (LaurentSeries k) F ∧ (orderOf h : k) ≠ 0 ∧
    (∀ g, (τ g).asIso.hom.left y = y ↔ g ∈ Subgroup.zpowers h) ∧
    let A := integralClosure (PowerSeries k) F
    ∃ (_ : IsLocalRing A) (m : Spec (.of A) ⟶ Z.left)
      (hm : m ≫ p.left = Spec.algebraMap (PowerSeries k) A ≫ d.p),
      IsOpenImmersion (pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm) ∧
      IsClosedImmersion (pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm) ∧
      m (IsLocalRing.closedPoint A) = y ∧
      ∃ ψ : A →ₐ[PowerSeries k] A, (∀ a, algebraMap A F (ψ a) = σ (algebraMap A F a)) ∧
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ m = m ≫ (τ h⁻¹).asIso.hom.left

/-- Geometric branch rotation, the central representatives and an extended
    evaluation give all the sheet tests on a marked component. -/
def MarkedTameSheetsStatement : Prop :=
  DiscParameterStatement.{u,u,u} → DiscSheetStatement.{u,max u v w} →
  TameBranchExtensionStatement.{u,max u v w,u,w,u} → TameSheetCentreStatement.{u,u,w} →
  NeutralDivisionStatement.{u,u,u} → SheetRotationStatement.{u,max u v w,u,w,u} →
  ∀ (R : BasedDatum.{w,u,u}) {Θ : Type v} [Group Θ] (δ : Θ →* R.datum.Aut)
    {B : Scheme.{u}} {X : Over B} [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom]
    {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    [IsFinite π.left] [IsFinite P.hom] [Etale (π.left ∣_ rs)] [Etale P.hom]
    {J : CommGroupScheme C.left} (H : RegularTorusChart rs π P J R.X)
    {W : GroupScheme X.left} {F : DeckSections P W (weylAction δ)}
    {α : W.SchemeAction T} {hπ : α.IsInvariant π},
    SimplyTransitiveOver X rs π α → F.IsSplitting → H.HasDiscCentre R →
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {s : Spec (.of k) ⟶ B}
    {a : Parameter X C (Over.mk s)} {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {L : Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ)) ×
      Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ))}
    [IsNoetherian (splitCameralCover X P π a).left]
    (A : SplitComponent X π F α hπ a t r L), Set.range (t ≫ π.left) ⊆ (rs : Set _) →
  ∀ (ev : TorusEvaluation X π P J R.X a), ev.RespectsDeck δ F α hπ → ev.Extends H →
    (∀ (D : NeutralKernel.Support (X := Over.mk (Hitchin.projection X (Over.mk s))) (centralizer X J a))
       (y : A.exceptional rs), IsClosed ({y.val} : Set (ComponentDeck.part A.point)) →
       (A.stabilizerAt y.val).map L.2.subtype = (A.weylInertiaAt y.val).map inl →
       ∀ (hv : A.projection.left y.val ∈ D.bad) (d : D.Disc ⟨A.projection.left y.val, hv⟩),
         d.HasRotatingBranch A.projection y.val A.deck) →
    A.HasTameSheets R δ H

end Langlands.Ngo.Hitchin
