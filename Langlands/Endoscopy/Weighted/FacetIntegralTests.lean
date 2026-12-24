import Langlands.Endoscopy.Weighted.FacetHyperspecialLatticeProof
import Langlands.Endoscopy.Weighted.FacetOrbitTests

/-! # Reduction of the integral Lie lattice at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u u' g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {C : LocalLevi π ρ S} {a : TestPinning C}
  {w : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k}
  {e : (a.data P).Expansion w} {N : ℕ}

namespace TestPinning

variable (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) (hC : C.Integral)

include hp hr hC in
/-- The geometric toral orbit meets the geometric model lattice precisely for
integral toral parameters. The conjugator in the reverse direction is the identity. -/
theorem geometric_orbit_integral_iff (e : (a.data P).Expansion w)
    (X : ToralPoint D (SeparableClosure F)) :
    (∃ g : GeometricLie.Points (SeparableClosure F) C.G,
      adjoint C.G (SeparableClosure F) g (e.chart.expand (X, 0)) ∈ C.geometricLattice) ↔
    ∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ) := by
  constructor
  · rintro ⟨g, hg⟩
    have hb : e.chart.splitBound 0 0 (adjoint C.G (SeparableClosure F) g
        (e.chart.expand (X, 0))) := by
      simpa [Chart.splitBound, rootDepth] using (mem_iff_of_integral hp hr C hC a e _).mp hg
    simpa using orbitDepth hp hr e.fromWords.normalizedBy 0 0 X g hb
  · intro hx
    refine ⟨1, (mem_iff_of_integral hp hr C hC a e _).mpr ?_⟩
    simp [hx]

include hp hr hC in
theorem origin_admissible (ht : e.chart.Realizes t) : t.Admissible 0 0 := by
  exact ⟨Transport.position_zero_iff.mpr ((testLatticeStatement hp hr C hC a e).2 t ht),
    by simp [TamePoint, (CharP.char_is_prime k (ringChar k)).ne_one],
    by simp [(CharP.char_is_prime k (ringChar k)).ne_one]⟩

/-- Reduction defined on the given model's integral Lie lattice. -/
def integralReduction (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (ht : e.chart.Realizes t) (f : e.chart.Coordinates)
    (X : ↥(RationalLie.lattice C.B)) : t.grade 0 0 :=
  f.reduce 0 0 t (ht.leading_range 0 (origin_admissible hp hr hC ht).1 f).le
    ⟨X.val, (Set.ext_iff.mp ((testLatticeStatement hp hr C hC a e).1 f) X.val).mpr X.property⟩

variable (ht : e.chart.Realizes t) (f : e.chart.Coordinates)

theorem integralReduction_surjective :
    Function.Surjective (integralReduction hp hr hC ht f) := by
  intro z
  obtain ⟨X, hx⟩ := f.reduce_surjective 0 0 t
    (ht.leading_range 0 (origin_admissible hp hr hC ht).1 f) z
  exact ⟨⟨X.val, (Set.ext_iff.mp ((testLatticeStatement hp hr C hC a e).1 f) X.val).mp
    X.property⟩, hx⟩

theorem integralReduction_eq_iff (X Y : ↥(RationalLie.lattice C.B)) :
    integralReduction hp hr hC ht f X = integralReduction hp hr hC ht f Y ↔
      X.val - Y.val ∈ f.strict 0 0 := by
  unfold integralReduction
  rw [← sub_eq_zero, ← map_sub, f.reduce_zero_iff]
  rfl

include hp hr hC in
/-- The integral indicator is the inflation of exactly one finite function. -/
theorem inflate_integral_iff (hv : t.Position 0) (φ : t.grade 0 0 → ℂ) :
    ht.inflate f hv φ = (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ)) ↔
    φ = fun _ => 1 := by
  have hone : ht.inflate f hv (fun _ : t.grade 0 0 => 1) =
      (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ)) :=
    test_indicator testLatticeStatement hp hr C hC a e f (ht.leading_range 0 hv f).le
  rw [← hone]
  refine ⟨fun hh => ?_, fun hh => by rw [hh]⟩
  funext z
  obtain ⟨X, rfl⟩ := f.reduce_surjective 0 0 t (ht.leading_range 0 hv f) z
  simpa only [Chart.Realizes.inflate, dite_eq_left X.property] using congrFun hh X.val

end TestPinning

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {π' : UnramifiedQuotient F' Γ} {E : LocalLevi π' ρ S} {a' : TestPinning E}
  {e' : (a'.data Q).Expansion w} {n : ℕ}

/-- For a common pair of test charts, either integral indicator forces the other. -/
theorem TameCommonFacets.integral_tests_iff (Z : TameCommonFacets e.chart e'.chart w t n)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (hE : E.Integral) (hv : t.Position 0) (φ : t.grade 0 0 → ℂ) :
    (Z.tests 0 0 hv φ).1 = (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ)) ↔
    (Z.tests 0 0 hv φ).2 = (RationalLie.lattice E.B).indicator (fun _ => (1 : ℂ)) :=
  (TestPinning.inflate_integral_iff hp hr hC Z.real Z.f hv φ).trans
    (TestPinning.inflate_integral_iff hp hr hE Z.real' Z.g hv φ).symm

end Langlands.Endoscopy.Weighted.Facet
