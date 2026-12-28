import Langlands.Endoscopy.Weighted.RelativeBaseChange
import Langlands.Endoscopy.Weighted.RelativeFunction
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # The relative determinant on geometric semisimple classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Endoscopy.SimultaneousTransfer Langlands.LocalField
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.RelativeBlock

universe t u s
variable {F : Type t} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {θ : G ≅ G} {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "Gbar" => Functor.obj (bc) G

/-- Geometric twisted conjugacy by a point centralizing the given cocharacter. -/
def geometricLevi (θ : G ≅ G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (x y : rationalPoints G) : Prop :=
  ∃ g : rationalPoints Gbar, (bc).map χ ≫ ((Gbar).innerIso g).hom = (bc).map χ ∧
    (rationalTwist ((bc).mapIso θ)).conj g (baseChangeBasePoint (toAlgebraicClosure F) G x) =
      baseChangeBasePoint (toAlgebraicClosure F) G y

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem adjoint_extension (x : rationalPoints G) :
    ((bc).mapIso (adjointAt θ x)).hom =
      (adjointAt ((bc).mapIso θ) (baseChangeBasePoint (toAlgebraicClosure F) G x)).hom := by
  rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
  rfl

theorem geometricLevi.relative_eq {x y : rationalPoints G} (h : geometricLevi θ χ x y)
    (hx : χ ≫ (adjointAt θ x).hom = χ) (hy : χ ≫ (adjointAt θ y).hom = χ) :
    relativeFunction θ isSplitTorus_gm χ x = relativeFunction θ isSplitTorus_gm χ y := by
  obtain ⟨g, hg, hxy⟩ := h
  rw [relativeFunction_eq_delta _ _ _ _ hx, relativeFunction_eq_delta _ _ _ _ hy]
  symm
  apply delta_eq_of_geometric_intertwine (K := AlgebraicClosure F) isSplitTorus_gm hy hx
    ((Gbar).innerIso g) hg
  change ((bc).mapIso (adjointAt θ y)).hom ≫ _ = _ ≫ ((bc).mapIso (adjointAt θ x)).hom
  rw [adjoint_extension, adjoint_extension, ← hxy, adjointAt_conj]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] {X : Type u} [TopologicalSpace X] {Y : Type s} [TopologicalSpace Y]
  {j : X → rationalPoints G} {π : X → Y}

/-- A presentation of classes by rational points. Each orbit specializes to a
semisimple point, and the specializations over a common label are geometrically
conjugate in the Levi. -/
structure ClassChart (θ : G ≅ G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (j : X → rationalPoints G) (π : X → Y) where
  cont : Continuous j
  quotient : IsQuotientMap π
  fixed : ∀ x, χ ≫ (adjointAt θ (j x)).hom = χ
  ss : X → X
  semisimple : ∀ x, TwistedSemisimple θ (j (ss x))
  specializes : ∀ x, j (ss x) ∈ closure {y | ∃ g : rationalPoints G,
    g ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) ∧ (rationalTwist θ).conj g (j x) = y}
  geometric : ∀ x y, π x = π y → geometricLevi θ χ (j (ss x)) (j (ss y))

namespace ClassChart
variable (C : ClassChart θ χ j π)

include C in
theorem specialization (x : X) :
    relativeFunction θ isSplitTorus_gm χ (j (C.ss x)) = relativeFunction θ isSplitTorus_gm χ (j x) := by
  refine closure_minimal (t := {y | relativeFunction θ isSplitTorus_gm χ y =
      relativeFunction θ isSplitTorus_gm χ (j x)}) ?_
    (isClosed_eq (continuous_relativeFunction θ isSplitTorus_gm χ) continuous_const) (C.specializes x)
  rintro _ ⟨g, hg, rfl⟩
  exact relativeFunction_conj θ χ g (j x) hg (C.fixed x)

include C in
theorem factors : Function.FactorsThrough (relativeFunction θ isSplitTorus_gm χ ∘ j) π := by
  intro x y h
  exact (C.specialization x).symm.trans (((C.geometric x y h).relative_eq
    (C.fixed (C.ss x)) (C.fixed (C.ss y))).trans (C.specialization y))

/-- The common transverse determinant on the class. -/
def value (C : ClassChart θ χ j π) : Y → F :=
  relativeFunction θ isSplitTorus_gm χ ∘ j ∘ Function.surjInv C.quotient.surjective

theorem value_apply (x : X) : C.value (π x) = relativeFunction θ isSplitTorus_gm χ (j x) :=
  C.factors (Function.surjInv_eq C.quotient.surjective (π x))

theorem continuous : Continuous C.value := by
  apply C.quotient.continuous_iff.mpr
  rw [show C.value ∘ π = relativeFunction θ isSplitTorus_gm χ ∘ j from funext C.value_apply]
  exact (continuous_relativeFunction θ isSplitTorus_gm χ).comp C.cont

theorem determinant (x : X) : delta (C.fixed (C.ss x)) = C.value (π x) := by
  rw [C.value_apply, ← C.specialization x, relativeFunction_eq_delta _ _ _ _ (C.fixed (C.ss x))]

variable [CharZero F]

theorem equisingular (x : X) : Equisingular (Dynamic.centralizer χ) (adjointAt θ (j x)) ↔
    C.value (π x) ≠ 0 := by
  rw [C.value_apply, equisingular_iff_relativeFunction θ χ (j x) (C.fixed x)]

theorem blocks (x : X) (h : C.value (π x) ≠ 0) :
    sqrtDiscriminant θ (j (C.ss x)) =
      (twistedDiscriminantFactor F ((leviAction (C.fixed (C.ss x))).prodCongr
        (action (C.fixed (C.ss x)))) : ℂ) := by
  have hd : delta (C.fixed (C.ss x)) ≠ 0 := by rw [C.determinant]; exact h
  have he := (equisingular_iff isSplitTorus_gm (C.fixed (C.ss x))).mpr hd
  change (twistedDiscriminantFactor F (Lie.targetEquiv (adjointAt θ (j (C.ss x))) F) : ℂ) = _
  rw [twistedDiscriminantFactor, twistedDiscriminantFactor,
    discriminant isSplitTorus_gm (C.fixed (C.ss x)) he,
    Unramified.twistedDiscriminant_prodCongr _ _ hd]
  rfl

theorem levi_ne_zero (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (x : X) (h : C.value (π x) ≠ 0) : twistedDiscriminantFactor F (leviAction (C.fixed (C.ss x))) ≠ 0 := by
  have hn := (C.semisimple x).sqrtDiscriminant_ne_zero hG hθ
  have hd : delta (C.fixed (C.ss x)) ≠ 0 := by rw [C.determinant]; exact h
  rw [C.blocks x h, Unramified.twistedDiscriminantFactor_prodCongr _ _ hd] at hn
  exact fun hz => hn (by rw [hz, Complex.ofReal_zero, zero_mul])

end ClassChart
end Langlands.Endoscopy.Weighted.RelativeBlock
