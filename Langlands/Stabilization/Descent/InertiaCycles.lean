import Langlands.Stabilization.Descent.DualCoordinates
import Langlands.Stabilization.Descent.IntegralEdge
import Langlands.Stabilization.TwistedElliptic.SpecialSeparation

/-! # Total Weil cycles for the integral edge -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj MonoidalCategory NumberField
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter TwistedElliptic TwistedElliptic.TorusDual

namespace DescentChart.DualCoordinates

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {F : Type} [Field F] {B C : CommGroupScheme (Spec (CommRingCat.of F))}
    {R : DescentChart L} {p : W →* Gal(AlgebraicClosure F/F)}
    {g : B.toGrp ⟶ C.toGrp} (e : R.DualCoordinates p g)

/-- Testing the total chain differential against dual points suffices. -/
theorem mem_cycles (c : WeilChain.Chains W (Adelic.X C) (Adelic.X B)) :
    c ∈ ChainCycles p g ↔ ∀ t : R.A,
      WeilChain.evaluate ((weilComplex p g).boundary (e.a t)).1
        ((weilComplex p g).boundary (e.a t)).2 c = 1 := by
  simp only [evaluate_boundary, MonoidHom.comp_apply, MonoidHom.mem_ker]
  constructor
  · intro h t
    rw [h, map_one]
  · intro h
    by_contra hn
    obtain ⟨χ,hχ⟩ := exists_hom_circle_ne_one hn
    obtain ⟨t,ht⟩ := e.a.surjective (Circle.toUnits.comp χ)
    apply hχ
    have ht' := h t
    rw [ht] at ht'
    exact Subtype.ext (congrArg Units.val ht')

variable {A H : Type} [CommGroup A] [Group H] [TopologicalSpace H]
    {P : InertiaCover L A H} {I : Type} [Group I] {f : I →* W}
    {D : InertiaDiagram R P f} {Z : D.Sharp}

/-- Lattice coordinates of an auxiliary character and of its displacement
under one inertia element. The vertex records the inverse displacement. -/
structure InertiaCharacter (e : R.DualCoordinates p g) (Z : D.Sharp) (i : I) where
  χ : Z.Z →* ℂˣ
  x : Lattice C
  y : Lattice B
  first : ∀ t, e.a t x = χ (Z.h t)
  second : ∀ z, e.b (Z.d z) y = χ z / χ (Z.action i z)

namespace InertiaCharacter

variable {e} {i : I} (u : e.InertiaCharacter Z i)

/-- The Weil bar together with its compensating vertex. -/
def cycle : ChainCycles p g := by
  refine ⟨WeilChain.bar (f i) u.x * WeilChain.vertex u.y, (e.mem_cycles _).mpr ?_⟩
  intro t
  rw [map_mul, WeilChain.evaluate_bar, WeilChain.evaluate_vertex]
  change ((e.a t)⁻¹ * TorusDual.action C (p (f i)) (e.a t)) u.x * pull g (e.a t) u.y = 1
  rw [← e.act₀, ← e.differential, ← Z.dh, MonoidHom.mul_apply, MonoidHom.inv_apply,
    u.first, u.first, u.second, Z.actH]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

variable [IsTopologicalGroup R.A]

theorem evaluate (a : R.liftedCycles) (z : Z.Z) (hz : Z.d z = R.p a.val.2) :
    e.evaluate (R.parameter a) u.cycle =
      u.χ (Z.h (R.q (a.val.1 (f i))) / (z⁻¹ * Z.action i z)) := by
  rw [e.evaluate_parameter]
  change WeilChain.evaluate _ _ (WeilChain.bar (f i) u.x * WeilChain.vertex u.y) = _
  rw [map_mul, WeilChain.evaluate_bar, WeilChain.evaluate_vertex, u.first,
    ← hz, u.second, map_div, map_mul, map_inv]
  simp [div_eq_mul_inv, mul_assoc, mul_comm]

end InertiaCharacter
end DescentChart.DualCoordinates

namespace DescentCharacterFibre.Edges

open GeometricCoefficients DescentFibre InertiaDiagram

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Global.Place F)}
    {R : DescentChart X.L} [IsTopologicalGroup R.A]
    {A H : Type} [CommGroup A] [Group H] [TopologicalSpace H] {P : InertiaCover X.L A H}
    {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
    {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
    (E : Edges M σ) (v : Outside V) {Z : (M.localDiagram v).Sharp}
    (hun : ∀ i z, Z.d z = 1 → Z.action i z = z)
    {B C : CommGroupScheme (Spec (CommRingCat.of F))} {g : B.toGrp ⟶ C.toGrp}
    {e : R.DualCoordinates X.base.projection.toMonoidHom g}

/-- Evaluation of the total cycle depends only on the restriction of the
chosen character to the auxiliary centre. -/
theorem evaluate_inertia (p : R.Parameters) {i : X.base.weilInertia v.val}
    (u : e.InertiaCharacter Z i) :
    e.evaluate p u.cycle = u.χ (E.ramification v Z hun p i).val := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective R.liftedBoundaries p
  obtain ⟨z,hz⟩ := Z.onto (R.p a.val.2)
  rw [show QuotientGroup.mk' _ a = R.parameter a from rfl,
    E.ramification_on v Z hun a z hz, u.evaluate a z hz]

open ClassFieldTheory.Global ClassFieldTheory.Local Global.CompletionPadic Weil.Local

include hun in
/-- Derive the integral edge from the transfer of elementary cycles.
The transfer formula is a condition on the groups and maps, independent
of the parameter being tested. -/
theorem integral_iff_of_transfer (Y : X.base.WeilModel)
    {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (w : Global.FinitePlace L) [w.asIdeal.LiesOver v.val.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    [Fintype Gal(w.adicCompletion L/v.val.adicCompletion F)]
    (D : Rep.{0} IntegerScalars.{0} Gal(w.adicCompletion L/v.val.adicCompletion F))
    [Module.Free IntegerScalars.{0} D]
    {T : Outside V → Type} [∀ u, CommGroup (T u)] {Q : Type} [CommGroup Q]
    (q : Multiplicative (localUnitsRepresentation v.val w ⊗ D).ρ.invariants →* T v)
    (hq : Function.Surjective q)
    (j : Z.d.ker →* (Multiplicative D →* ℂˣ)) (hj : Function.Injective j)
    (q₃ : (∀ u, T u) →* Q) (dual : R.Parameters → Q →* ℂˣ)
    (tr : ChainCycles X.base.projection.toMonoidHom g →* Q)
    (htr : ∀ p c, dual p (tr c) = e.evaluate p c)
    (hunit : ∀ (i : localInertia (padicField v.val)) (m : D),
      ∃ u : e.InertiaCharacter Z (Y.atInertia v.val i),
        (∀ z : Z.d.ker, u.χ z.val = j z (Multiplicative.ofAdd m)) ∧
        tr u.cycle = q₃ (Pi.mulSingle v
          (q (UnitNorm.probe v.val w D m (UnitNorm.reciprocity v.val w he i)))))
    (p : R.Parameters) :
    E.r v p ∈ (E.φ v).range ↔ ∀ x, dual p (q₃ (Pi.mulSingle v x)) = 1 := by
  refine E.integral_iff Y v Z hun w he D q hq j hj q₃ dual ?_ p
  intro a i m
  obtain ⟨u, hu, hc⟩ := hunit i m
  rw [← hc, htr, E.evaluate_inertia v hun _ u, hu]

end DescentCharacterFibre.Edges
end Langlands.Stabilization.Descent
