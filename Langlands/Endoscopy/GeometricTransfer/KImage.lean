import Langlands.Endoscopy.GeometricTransfer.KDiagram
import Langlands.Endoscopy.GeometricTransfer.KMatching
import Langlands.Endoscopy.GeometricTransfer.RealCuspInversion

/-! # The simultaneous and cuspidal images in real K-space Haar coordinates -/

noncomputable section
open Set
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer RealCusp
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)

abbrev MeasuredSource (C : KOrbital.Data K) := KOrbital.I C ⊗[ℂ] KOrbital.Mes C
abbrev MeasuredElliptic := ∀ e, (Z.upper e).measuredTests
abbrev MeasuredExtended := ∀ i, (Z.stable i).measuredTests

/-- All elliptic rows for transfer from the components of a common real K-space. -/
def rows (R : ∀ e i, (C i).Rows (Z.upper e).E) : Z.diagram.Rows :=
  fun e => KOrbital.matching C (Z.upper e).S (Z.upper e).W (Z.upper e).k (Z.upper e).T (R e)

def ellipticCoord : Z.MeasuredElliptic ≃ₗ[ℂ] Z.diagram.Elliptic :=
  LinearEquiv.piCongrRight fun e => (Z.upper e).measuredCoord

def extendedCoord : Z.MeasuredExtended ≃ₗ[ℂ] Z.diagram.Extended :=
  LinearEquiv.piCongrRight fun i => (Z.stable i).measuredCoord

/-- The extended family is invariant under each pair automorphism, compatible
with all relevant restrictions and zero after irrelevant restriction. -/
def Extends (x : Z.MeasuredExtended) (y : Z.MeasuredElliptic) : Prop :=
  Z.extendedCoord x ∈ Z.diagram.simultaneous ∧ ∀ e, x (Z.top e) = y e

set_option maxHeartbeats 1000000 in
theorem extends_iff (x : Z.MeasuredExtended) (y : Z.MeasuredElliptic) :
    Z.Extends x y ↔ Z.extendedCoord x ∈ Z.diagram.simultaneous ∧
      Z.diagram.forgetLevis (Z.extendedCoord x) = Z.ellipticCoord y := by
  let t : Z.MeasuredElliptic := fun e => x (Z.top e)
  have h : Z.ellipticCoord t = Z.ellipticCoord y ↔ t = y :=
    Z.ellipticCoord.injective.eq_iff
  have he : (∀ e, t e = y e) ↔ Z.ellipticCoord t = Z.ellipticCoord y :=
    (h.trans funext_iff).symm
  exact and_congr Iff.rfl he

theorem projected_iff (covered : Z.diagram.Covered) (y : Z.MeasuredElliptic) :
    Z.ellipticCoord y ∈ Z.diagram.projected ↔ ∃! x, Z.Extends x y := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx⟩ := Z.extendedCoord.surjective v.val
    refine ⟨x, (Z.extends_iff x y).mpr ?_, ?_⟩
    · rw [hx]
      exact ⟨v.property, hv⟩
    intro t ht
    obtain ⟨hm, he⟩ := (Z.extends_iff t y).mp ht
    have he' : (⟨Z.extendedCoord t, hm⟩ : Z.diagram.simultaneous) = v :=
      projectionInjective Z.diagram covered (he.trans hv.symm)
    apply Z.extendedCoord.injective
    rw [hx]
    exact congrArg Subtype.val he'
  · rintro ⟨x, hx, _⟩
    obtain ⟨hm, he⟩ := (Z.extends_iff x y).mp hx
    exact ⟨⟨Z.extendedCoord x, hm⟩, he⟩

/-- The source cuspidal subspace with its common Haar line. -/
def measuredCuspidal : Submodule ℂ (MeasuredSource C) :=
  Z.diagram.cuspidal.comap (KOrbital.testCoord C (KOrbital.I C)).toLinearMap

/-- The product of stable cuspidal invariant subspaces, with Haar lines. -/
def measuredCuspidalTarget : Submodule ℂ Z.MeasuredElliptic :=
  Z.diagram.cuspidalTarget.comap Z.ellipticCoord.toLinearMap

theorem mem_measuredCuspidal (x : MeasuredSource C) :
    x ∈ Z.measuredCuspidal ↔ ∀ p, Z.constant p (KOrbital.testCoord C (KOrbital.I C) x) = 0 :=
  Z.mem_cuspidal _

theorem mem_measuredCuspidalTarget (y : Z.MeasuredElliptic) :
    y ∈ Z.measuredCuspidalTarget ↔ ∀ e,
      ((∀ r, Z.restrict e r ((Z.upper e).measuredCoord (y e)) = 0) ∧
        (∀ r, Z.auxRestrict e r ((Z.upper e).measuredCoord (y e)) = 0)) ∧
      ∀ g ∈ Z.aut (Z.top e), g ((Z.upper e).measuredCoord (y e)) =
        (Z.upper e).measuredCoord (y e) := by
  constructor
  · intro h e
    have hm := (Submodule.mem_pi.mp (show Z.ellipticCoord y ∈ Z.diagram.cuspidalTarget from h))
      e (mem_univ _)
    exact ⟨(Z.mem_stableCuspidal e _).mp hm.1, hm.2⟩
  · intro h
    exact Submodule.mem_pi.mpr fun e _ => ⟨(Z.mem_stableCuspidal e _).mpr (h e).1, (h e).2⟩

variable (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)

theorem measured_coord (x : MeasuredSource C) :
    Z.ellipticCoord (Z.measuredTests L x) = Z.tests L (KOrbital.testCoord C (KOrbital.I C) x) :=
  funext (Z.measuredTests_apply L x)

/-- The two precise images in the measure lines and injectivity of transfer. -/
def MeasuredImage : Prop :=
  Function.Injective (Z.measuredTests L) ∧
  (∀ y : Z.MeasuredElliptic, y ∈ LinearMap.range (Z.measuredTests L) ↔ ∃! x, Z.Extends x y) ∧
  Z.measuredCuspidal.map (Z.measuredTests L) = Z.measuredCuspidalTarget

set_option maxHeartbeats 1000000 in
theorem measuredImage_of_image (covered : Z.diagram.Covered)
    (im : Z.diagram.Image (Z.tests L).toLinearMap) : Z.MeasuredImage L := by
  obtain ⟨hi, hr, hc⟩ := im
  refine ⟨?_, ?_, ?_⟩
  · intro x y he
    apply (KOrbital.testCoord C (KOrbital.I C)).injective
    apply hi
    exact (Z.measured_coord L x).symm.trans
      ((congrArg Z.ellipticCoord he).trans (Z.measured_coord L y))
  · intro y
    rw [← Z.projected_iff covered, ← hr]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (Z.measured_coord L x).symm⟩
    · rintro ⟨v, hv⟩
      obtain ⟨x, rfl⟩ := (KOrbital.testCoord C (KOrbital.I C)).surjective v
      exact ⟨x, Z.ellipticCoord.injective ((Z.measured_coord L x).trans hv)⟩
  · ext y
    change _ ↔ Z.ellipticCoord y ∈ Z.diagram.cuspidalTarget
    rw [← hc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (Z.measured_coord L x).symm⟩
    · rintro ⟨v, hv, he⟩
      obtain ⟨x, rfl⟩ := (KOrbital.testCoord C (KOrbital.I C)).surjective v
      exact ⟨x, hv, Z.ellipticCoord.injective ((Z.measured_coord L x).trans he)⟩

universe t
variable {Z L} {R : ∀ e i, (C i).Rows (Z.upper e).E}
  {A : Coordinates.{0,0,0,t} Z.diagram (Z.rows R)}
  {B : A.Tori} {patches : Set A.Patch}
  {F : Layers Z.diagram} {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}

set_option maxHeartbeats 1000000 in
/-- Elliptic inversion and comparison of the Levi filtrations, specialized to the
real K-space transfer rows and the product of real stable quotients. -/
theorem image_of_descent (ha : A.Descent B patches) (hr : A.Rows)
    (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)
    (comp : F.Comparison (Z.tests L).toLinearMap U)
    (covered : Z.diagram.Covered) (hs : F.SourceGrading) (hl : F.TargetLeading)
    (hp : F.ProperDetection) (hq : F.ProperLifting) :
    Function.Injective Z.diagram.projection ∧ Z.diagram.Image (Z.tests L).toLinearMap ∧
      Z.MeasuredImage L := by
  have ht' : Z.diagram.Transfers (Z.rows R) (Z.tests L).toLinearMap := fun e => ht e
  obtain ⟨hi, im⟩ := Coordinates.image ha hr ht' comp covered hs hl hp hq
  exact ⟨hi, im, Z.measuredImage_of_image L covered im⟩

end Langlands.Endoscopy.GeometricTransfer.KDiagram
