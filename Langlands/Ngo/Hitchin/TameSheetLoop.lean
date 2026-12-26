import Langlands.Ngo.Hitchin.SheetRotation
import Langlands.Ngo.Hitchin.TameNormLoop
import Langlands.Ngo.Hitchin.TameIntegralBoundary
import Langlands.Ngo.Hitchin.NeutralNorm

/-! # Loop comparison using one tame sheet of a cover -/

noncomputable section
universe u v w t e z
open CategoryTheory AlgebraicGeometry Multiplicative Representation
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Loop
open Langlands.LocalField.TameLaurent
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents

namespace Langlands.Ngo.Hitchin
open MarkedModification Local

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace NeutralKernel.Support.Disc

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {H₀ : CommGroupScheme X.left} {D : Support (X := X) H₀} {v₀ : D.bad} (d : D.Disc v₀)
  {J K H : CommGroupScheme X.left} {Z : Scheme.{u}} {p : Z ⟶ X.left}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type t} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (τ : G →* Aut (Over.mk p)) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (R : RootDatum L M N)
  {T : Over X.left} (l : T ⟶ Over.mk p) (f : T ⟶ d.overlap)
  {F : Type u} [Field F] (r : Γ(T.left, ⊤) →+* F)

/-- Values of a unit loop on the sheets through a chosen lift. -/
def loopValues (x : d.loops J) (g : G) : Fˣ :=
  Units.map r.toMonoidHom (E.sheetValue
    (deckSheet τ (V := T) (l := l.left) (Over.w l) g) (f ≫ d.loopPoint J x))

/-- Evaluate loops after mapping to a power of the restriction of units. -/
def loopCharacter (κ : H ⟶ K) : d.loops H →* (Multiplicative M →* Fˣ) :=
  MonoidHom.mk' (fun z => (Units.map r.toMonoidHom).comp (E.sheetCharacter U b R l
    (f ≫ d.loopPoint H z ≫ (CommGroupScheme.groupHom κ).hom.hom))) (by
    intro x y
    rw [map_mul, MonObj.mul_comp, MonObj.comp_mul, map_mul]
    apply MonoidHom.ext
    intro χ
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul])

end NeutralKernel.Support.Disc

attribute [local instance] NeutralKernel.Support.Disc.smoothModel
  NeutralKernel.Support.Disc.affineModel

namespace NeutralKernel.Support.Disc

/-- A point parameter and a sheet over the punctured disc with its rotation,
orders, extension test for the neutral fixed model and central sections of the
full group. The same lift and the same character pairing are used throughout. -/
def HasTameSheet {k : Type u} [Field k] [IsAlgClosed k] {X Z : Over (Spec (.of k))}
    {H : CommGroupScheme X.left} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀)
    (p : Z ⟶ X) (y : Z.left) (hy : IsClosed {y})
    {J K V : CommGroupScheme X.left} (E : UnitRestriction p.left J)
    {G : Type v} [Group G] [Fintype G] (τ : G →* Aut (Over.mk p.left))
    {I : Type w} [Fintype I] (U : PowerCoordinates J K I)
    (R : BasedDatum.{t,u,u}) (b : Module.Basis I ℤ R.Y) (ρ : Representation ℤ G R.Y)
    (C : PowerCoordinates K V G) (B : C.NeutralNorm (E.inducedAction τ U b ρ))
    (j₀ : H ⟶ C.fixedGroup (E.inducedAction τ U b ρ))
    (S : Subgroup R.datum.weylGroup) : Prop :=
  ∃ (u₀ : d.loops J) (_ : d.IsParameter p E y hy u₀)
    (F : Type u) (_ : Field F) (_ : Algebra (LaurentSeries k) F) (_ : Algebra (PowerSeries k) F)
    (_ : IsScalarTower (PowerSeries k) (LaurentSeries k) F) (_ : FiniteDimensional (LaurentSeries k) F)
    (c : Coordinates k F) (ζ : kˣ) (σ : F ≃ₐ[LaurentSeries k] F) (h : G) (s : R.datum.weylGroup)
    (T : Over X.left) (l : T ⟶ Over.mk p.left) (f : T ⟶ d.overlap)
    (r : Γ(T.left, ⊤) →+* F) (β : T ⟶ T),
    IsPrimitiveRoot (ζ : k) (Module.finrank (LaurentSeries k) F) ∧ IsGenerator c ζ σ ∧
    orderOf h = Module.finrank (LaurentSeries k) F ∧ Subgroup.zpowers s = S ∧
    s ^ Module.finrank (LaurentSeries k) F = 1 ∧
    (∀ x n, R.datum.toPerfPair (s.val.weightMap x) (ρ h n) = R.datum.toPerfPair x n) ∧
    β ≫ f = f ∧ β ≫ l = l ≫ (τ h⁻¹).asIso.hom ∧ (∀ z, r (β.left.appTop z) = σ (r z)) ∧
    let a := d.loopValues E τ l f r u₀
    let ev := d.loopCharacter E U b R.datum l f r (j₀ ≫ C.fixedInclusion (E.inducedAction τ U b ρ))
    let ev' := d.loopCharacter E U b R.datum l f r B.inc
    (tameOrder c (a 1)).toAdd = 1 ∧ (∀ g, g ∉ Subgroup.zpowers h → tameOrder c (a g) = 1) ∧
    (∀ z, tameNeutral c s.val.weightMap (ev' z) → ∃ t, z = sectionLoop (d.model B.fixed.group) t) ∧
    letI := discResidue k
    ∃ sec : (Multiplicative (R.X ⧸ Q R) →* kˣ) → rationalPoints (d.model H),
      Function.Surjective (reductionComponent k (d.model H) ∘ sec) ∧
      (∀ χ, ev (sectionLoop (d.model H) (sec χ)) = (tameCentre R s σ χ).val) ∧
      ∀ x, reductionComponent k (d.model H) x = 1 →
        tameNeutral c s.val.weightMap (ev (sectionLoop (d.model H) x))

end NeutralKernel.Support.Disc

/-- One sheet satisfying the specified geometric tests suffices for the
integral boundary and the modification formula, using a common class map. -/
def TameSheetLoopStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X Z : Over (Spec (.of k)))
    [IsIntegral X.left] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [IsIntegral Z.left] [IsProper Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ X) [IsFinite p.left] [Flat p.left]
    [LocallyOfFinitePresentation p.left] {H : CommGroupScheme X.left}
    [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (D : NeutralKernel.Support (X := X) H) (v₀ : D.bad) (d : D.Disc v₀)
    (y : Z.left) (hy : IsClosed {y}), p.left y = v₀.val →
  ∀ {J K V H' : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] [Smooth H'.X.hom] [IsAffineHom H'.X.hom]
    [GeometricallyConnected H'.X.hom] (E : UnitRestriction p.left J)
    {G : Type v} [Group G] [Fintype G] (τ : G →* Aut (Over.mk p.left))
    {I : Type w} [Fintype I] (U : PowerCoordinates J K I)
    (R : BasedDatum.{t,u,u}) (b : Module.Basis I ℤ R.Y) (ρ : Representation ℤ G R.Y)
    (C : PowerCoordinates K V G) (B : C.NeutralNorm (E.inducedAction τ U b ρ))
    [IsAffineHom B.fixed.group.X.hom]
    (i : H' ⟶ H) (j₀ : H ⟶ C.fixedGroup (E.inducedAction τ U b ρ))
    (q : R.Y →+ picardComponents X H') {A : Type e} [Group A] (π : A →* R.datum.weylGroup),
    let j := B.fixed.factor (i ≫ j₀)
    Function.Injective (picardComponentsMap X j) →
    (∀ n, picardComponentsMap X j (q n) =
      picardComponentsMap X B.norm ((U.latticeDegree (E.modificationDegree p) b).symm n)) →
    d.HasTameSheet p y hy E τ U R b ρ C B j₀ π.range →
    ∃ val : d.loops H →* Multiplicative (cocharacterRep R π).Coinvariants,
      HasIntegralBoundary.{u,t,e,z} R π (d.model H) val ∧
      d.ComputesLoopClasses i (cocharacterRep R π) val q

end Langlands.Ngo.Hitchin
