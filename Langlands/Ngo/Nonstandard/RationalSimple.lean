import Langlands.Ngo.Nonstandard.IntrinsicJets
import Langlands.Ngo.Nonstandard.SimpleSpecialization

/-! # Interpolation and simple zeros with rational marked discs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat CameralJetCoordinates MarkedDisc

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X : Over (sp k)} {n N : ℕ}
    {δ : Fin n → FormalDisc X (𝟙 (sp k))}

namespace MarkedDisc

/-- The underlying points of the rational marks on the original curve. -/
def support (δ : Fin n → FormalDisc X (𝟙 (sp k))) : Set X.left :=
  ⋃ i, Set.range (δ i).point

theorem support_eq [Fintype k] {C : Over X.left} (R : RationalSectionChart C δ)
    (hd : Function.Injective (fun i => (δ i).point)) (N : ℕ) :
    (R.coordinates hd N).markedSupport = support δ := by
  change (⋃ i, Set.range (geometricDisc δ i).point) = ⋃ i, Set.range (δ i).point
  refine congrArg Set.iUnion (funext fun i => ?_)
  rw [geometricDisc, point_extend]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨IsLocalRing.closedPoint (AlgebraicClosure k), ?_⟩
    rw [Scheme.Hom.comp_apply]
    exact congrArg (δ i).point (Subsingleton.elim _ _)

end MarkedDisc

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto RationalSectionChart.add RationalSectionChart.mod
  RationalSectionChart.finV RationalSectionChart.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV CameralJetCoordinates.finite
  LinearJetFiber.addV LinearJetFiber.modV LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW

variable (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left}

/-- The geometric discriminant has only simple zeros off the marked support,
for every embedding of the coefficient field into the algebraic closure. -/
def SimpleOutside (δ : Fin n → FormalDisc X (𝟙 (sp k)))
    (s : Parameter X (H.E.twistedBase D) (Over.mk (Spec.algebraMap k L))) : Prop :=
  ∀ (χ : L →ₐ[k] AlgebraicClosure k) (x : sp (AlgebraicClosure k) ⟶ X.left),
    x ≫ X.hom = Spec.algebraMap k (AlgebraicClosure k) →
    x (IsLocalRing.closedPoint (AlgebraicClosure k)) ∉ MarkedDisc.support δ →
    H.SimpleAt (MarkedDisc.change χ s) x

section
variable [Fintype k] (R : RationalSectionChart (H.E.twistedBase D) δ)
    (hd : Function.Injective (fun i => (δ i).point))

theorem simpleOutside_iff (v : L ⊗[k] R.V) (N : ℕ) :
    H.SimpleOutside δ (representedSections R.e L v) ↔ H.SimpleSections (R.coordinates hd N) v := by
  unfold SimpleOutside SimpleSections
  rw [support_eq R hd N]
  refine forall_congr' fun χ => ?_
  rw [R.change_representedSections χ v]
  rfl

end

variable [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom]

/-- Every prescription on distinct rational truncated discs lifts over the
finite ground field once the twist is sufficiently positive. -/
theorem rationalInterpolationThreshold (n N : ℕ) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ δ : Fin n → FormalDisc X (𝟙 (sp k)), Function.Injective (fun i => (δ i).point) →
      ∀ u : Target (H.E.twistedBase D) δ N,
      ∃ s : Parameter X (H.E.twistedBase D) (Over.mk (𝟙 (sp k))),
        ∀ i, toFamily (δ i) (RingHom.id k) spec_id_comp N ≫ s = u i := by
  let _ := Fintype.ofFinite k
  obtain ⟨d, ht⟩ := H.jetThreshold n N
  refine ⟨d, ?_⟩
  intro D hD δ hd u
  obtain ⟨R⟩ := H.rationalSectionChart δ D
  exact R.interpolate hd u (ht D hD (R.coordinates hd N))

/-- After arbitrary local prescriptions, a section with simple discriminant
away from the rational marks exists over every sufficiently large finite extension. -/
theorem rationalSimpleThreshold (n N : ℕ) (hN : 2 ≤ N) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ δ : Fin n → FormalDisc X (𝟙 (sp k)), Function.Injective (fun i => (δ i).point) →
      ∀ u : Target (H.E.twistedBase D) δ N,
      ∃ m : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Finite L], m ≤ Module.finrank k L →
        ∃ s : Parameter X (H.E.twistedBase D) (Over.mk (Spec.algebraMap k L)),
          Realizes u (algebraMap k L) s ∧ H.SimpleOutside δ s := by
  let _ := Fintype.ofFinite k
  let _ : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨d, ht⟩ := H.fiberThreshold n N hN
  refine ⟨d, ?_⟩
  intro D hD δ hd u
  obtain ⟨R⟩ := H.rationalSectionChart δ D
  let J := R.coordinates hd N
  obtain ⟨h,hg⟩ := ht D hD J
  have he := R.compatible hd N h (R.value u)
  have generic := hg h (R.value u) R.e he
  obtain ⟨m, hm⟩ := generic.sections_large he (J.hasSection_of_generic h (R.value u) ⊤ (by trivial))
  refine ⟨m, ?_⟩
  intro L _ _ _ hL
  obtain ⟨v, _, jets, simple⟩ := hm L hL
  let χ : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  exact ⟨representedSections R.e L v, (R.realizes_iff_sectionOver hd u χ v).mpr (jets χ),
    (H.simpleOutside_iff R hd v N).mpr simple⟩

end CameralChartData
end Langlands.Ngo.Nonstandard
