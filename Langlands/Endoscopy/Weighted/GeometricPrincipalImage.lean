import Langlands.Endoscopy.Weighted.RestrictedPrincipalImage
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof

/-! # A geometric model for the principal image in the sum of local classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
open _root_.AlgebraicGeometry GroupScheme GaloisPoint GroupTheory
open scoped CategoryTheory.MonObj Classical
universe u t w r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    {R : OrbitFamily S J I} {A : FrobeniusCentralizer R.center} (P : R.LocalAction A)
    (k : Type w) [Field k] [Finite k] (H : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType H.X.hom]

/-- A presentation of the geometric points by adeles modulo principal and integral
points. The level is allowed to be smaller than the model at bad places. -/
structure GeometricQuotient where
  level : ∀ i, Subgroup (J i)
  lang : ∀ i, ∀ a ∈ level i, ∃ b, a * P.F i b = b
  project : R.center →* geometricPoints k H
  onto : Function.Surjective project
  kernel : project.ker = A.principal ⊔ R.productLevel level
  equivariant : ∀ a, project (A.frob a) = geometricFrobeniusOnPoints k H.toGrp (project a)

namespace GeometricQuotient

/-- Geometric Frobenius on components, induced from the coefficient action. -/
def onComponents : componentGroup k H ≃* componentGroup k H :=
  (pointComponents k H).2.2.choose_spec.choose (FiniteField.geometricFrobenius k (AlgebraicClosure k))

theorem onComponents_apply (a : geometricPoints k H) :
    componentProjection k H (geometricFrobeniusOnPoints k H.toGrp a) =
      onComponents k H (componentProjection k H a) :=
  (pointComponents k H).2.2.choose_spec.choose_spec.2.1 _ a

abbrev ComponentClasses := GroupTheory.TwistCoinvariants (onComponents k H)

variable {P k H} (D : GeometricQuotient P k H)

/-- The obstruction in the Frobenius coinvariants of the geometric components. -/
def obstruction : R.center →* ComponentClasses k H :=
  LocalAction.componentClass D.project (componentProjection k H) (onComponents k H)

theorem obstruction_surjective : Function.Surjective D.obstruction :=
  (QuotientGroup.mk'_surjective _).comp ((pointComponents k H).1.comp D.onto)

theorem obstruction_ker : D.obstruction.ker = A.principal ⊔ A.boundary.range := by
  apply P.componentClass_ker D.project (componentProjection k H) (geometricFrobeniusOnPoints k H.toGrp)
    (onComponents k H) D.level D.lang D.onto (pointComponents k H).1 D.kernel D.equivariant
    (onComponents_apply k H)
  intro a ha
  obtain ⟨b, _, hb⟩ := (neutralPoint k H).2.2.2.1 a ha
  exact ⟨b, hb⟩

/-- The obstruction, factored through the direct sum of local coinvariants. -/
def descend : Multiplicative P.Classes →* ComponentClasses k H :=
  (QuotientGroup.lift A.boundary.range D.obstruction
    (by rw [D.obstruction_ker]; exact le_sup_right)).comp P.equiv.symm.toMonoidHom

theorem descend_proj (x : R.center) : D.descend (P.proj x) = D.obstruction x := by
  have h : P.equiv (QuotientGroup.mk x) = P.proj x := rfl
  rw [← h, descend, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

/-- The class of the modification at one place, in additive notation. -/
def localClass (i : V) : P.Local i →+ Additive (ComponentClasses k H) :=
  (MonoidHom.toAdditiveRight D.descend).comp (DFinsupp.singleAddHom _ i)

theorem localClass_component (i : V) (a : J i) :
    D.localClass i (P.component i a) = Additive.ofMul (D.obstruction (R.single i a)) := by
  rw [← D.descend_proj]
  change Additive.ofMul (D.descend (Multiplicative.ofAdd (DFinsupp.single i (P.component i a)))) = _
  rw [← P.coordinates_single]
  rfl

theorem principal_image : A.principal.map P.proj =
    (AddMonoidHom.toMultiplicative (DFinsupp.sumAddHom D.localClass)).ker := by
  apply P.principal_image D.localClass D.obstruction
  · exact D.obstruction_ker
  · intro i a
    rw [D.localClass_component]
    rfl

theorem total (a : R.center) : P.total D.localClass a = Additive.ofMul (D.obstruction a) := by
  have hk : A.boundary.range ≤ D.obstruction.ker := by rw [D.obstruction_ker]; exact le_sup_right
  have h := P.total_eq D.localClass D.obstruction hk
    (fun i z => by rw [D.localClass_component]; rfl) a
  exact congrArg Multiplicative.toAdd h.symm

theorem sum_surjective : Function.Surjective (DFinsupp.sumAddHom D.localClass) := by
  intro b
  obtain ⟨x, hx⟩ := D.obstruction_surjective b.toMul
  exact ⟨P.coordinates x, (D.total x).trans (congrArg Additive.ofMul hx)⟩

/-- A matching test using the geometric class and the individual local twists. -/
theorem matching (c : R.Members) (Z : Finset V)
    (hout : ∀ i, i ∉ Z → P.component i ((R.place i).twist (c.val i)) = 0) (j : R.center) :
    R.parameter c / (A.frob j)⁻¹ ∈ A.principal ⊔ A.boundary.range ↔
      ∑ i ∈ Z, D.localClass i (P.component i ((R.place i).twist (c.val i))) =
        -Additive.ofMul (D.obstruction j) := by
  rw [P.match_inverse_frob D.localClass D.principal_image c Z hout j, D.total]

end GeometricQuotient
end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
