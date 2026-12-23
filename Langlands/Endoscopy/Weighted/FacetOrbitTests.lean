import Langlands.Endoscopy.Weighted.FacetTameTests
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetOrbitDepthProof
import Langlands.Endoscopy.Weighted.FacetMotion

/-! # Support of inflated tests on geometric toral orbits -/


noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {e N : ℕ}
  {v : ToralPoint D ℚ} {d : ℚ}

namespace Chart.Realizes

/-- Inflate a grade function on one side of a realized transport. -/
def inflate (hc : C.Realizes t) (f : C.Coordinates) (hv : t.Position v)
    (φ : t.grade v d → ℂ) (y : RationalLie.Space C.G) : ℂ :=
  if hy : y ∈ f.lattice v d then φ (f.reduce v d t (hc.leading_range d hv f).le ⟨y, hy⟩) else 0

/-- A single character of valuation below the cut forces vanishing on the entire orbit. -/
theorem inflate_zero (hc : C.Realizes t) (f : C.Coordinates) (hv : t.Position v)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) {X : ToralPoint D B.tameField}
    (hlt : ∃ χ, P.graded.val (X χ) < (d : WithTop ℚ)) (φ : t.grade v d → ℂ) :
    Set.EqOn (hc.inflate f hv φ) 0 {y | C.OnOrbit X y} := by
  intro y hy
  exact Chart.OnOrbit.test_zero (f := f) (X := X) hy orbitDepth hp hr hw hlt
    (hc.leading_range d hv f).le φ

/-- Above the cut, only the restriction to the nilpotent cone matters. -/
theorem inflate_congr (hc : C.Realizes t) {f : C.Coordinates} (hv : t.Position v)
    {M : Residual t v} {U : Compact f M} {L : M.Grading} (hs : U.NilpotentSupport L)
    {X : ToralPoint D B.tameField} (hlt : ∀ χ, (d : WithTop ℚ) < P.graded.val (X χ))
    {φ ψ : t.grade v d → ℂ} (he : Set.EqOn φ ψ {z | L.Nilpotent d z}) :
    Set.EqOn (hc.inflate f hv φ) (hc.inflate f hv ψ) {y | C.OnOrbit X y} := by
  intro y hy
  unfold inflate
  split
  · rename_i h
    exact he (hs d X hlt ⟨y, h⟩ hy)
  · rfl

end Chart.Realizes

namespace TameCommonFacets

variable (Z : TameCommonFacets C E w t e) (h : t.Admissible v d)

/-- The two components are the individual inflations, with no restriction on root values. -/
theorem tests_eq_inflate (hv : t.Position v) (φ : t.grade v d → ℂ) :
    Z.tests v d hv φ = (Z.real.inflate Z.f hv φ, Z.real'.inflate Z.g hv φ) := rfl

/-- One grading for both orbit conditions at an admissible pair. -/
def grading (Z : TameCommonFacets C E w t e) (h : t.Admissible v d) : (Z.atAdmissible h).M.Grading :=
  ((Z.atAdmissible h).graded h.tame_roots).choose

theorem grading_left : (Z.atAdmissible h).left.NilpotentSupport (Z.grading h) :=
  ((Z.atAdmissible h).graded h.tame_roots).choose_spec.1

theorem grading_right : (Z.atAdmissible h).right.NilpotentSupport (Z.grading h) :=
  ((Z.atAdmissible h).graded h.tame_roots).choose_spec.2.1

theorem grading_split (hc : C.MaxApartment) : (Z.grading h).Split :=
  ((Z.atAdmissible h).graded h.tame_roots).choose_spec.2.2 hc

/-- Tests vanish on geometric orbits of strictly smaller depth in both fields. -/
theorem tests_zero (hv : t.Position v) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {X : ToralPoint D B.tameField} {Y : ToralPoint D B'.tameField}
    (hx : ∃ χ, P.graded.val (X χ) < (d : WithTop ℚ))
    (hy : ∃ χ, Q.graded.val (Y χ) < (d : WithTop ℚ)) (φ : t.grade v d → ℂ) :
    Set.EqOn (Z.tests v d hv φ).1 0 {x | C.OnOrbit X x} ∧
    Set.EqOn (Z.tests v d hv φ).2 0 {y | E.OnOrbit Y y} :=
  ⟨Z.real.inflate_zero Z.f hv hp hr Z.norm hx φ,
    Z.real'.inflate_zero Z.g hv hp hr Z.norm' hy φ⟩

/-- The same restriction on a single finite grade controls both deeper orbits. -/
theorem tests_congr {X : ToralPoint D B.tameField} {Y : ToralPoint D B'.tameField}
    (hx : ∀ χ, (d : WithTop ℚ) < P.graded.val (X χ))
    (hy : ∀ χ, (d : WithTop ℚ) < Q.graded.val (Y χ)) {φ ψ : t.grade v d → ℂ}
    (he : Set.EqOn φ ψ {z | (Z.grading h).Nilpotent d z}) :
    Set.EqOn (Z.tests v d h.1 φ).1 (Z.tests v d h.1 ψ).1 {x | C.OnOrbit X x} ∧
    Set.EqOn (Z.tests v d h.1 φ).2 (Z.tests v d h.1 ψ).2 {y | E.OnOrbit Y y} :=
  ⟨Z.real.inflate_congr h.1 (Z.grading_left h) hx he,
    Z.real'.inflate_congr h.1 (Z.grading_right h) hy he⟩

/-- Given finite-field raising, a nilpotent class admits one pair of compact lifts
and one direction for arbitrarily small steps. The entire old coset lies in the
original residual orbit, and its two tests are those of a nearby singleton. -/
theorem nearby_nilpotent (hRaise : GradedNilpotent.GradedNilpotentRaisingStatement.{r})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hc : C.MaxApartment) {X : t.grade v d} (hx : (Z.grading h).Nilpotent d X) :
    ∃ (g : (Z.atAdmissible h).M.H) (a : (Z.atAdmissible h).left.K)
      (b : (Z.atAdmissible h).right.K) (m : D.X →ₗ[ℤ] ℤ),
      (Z.atAdmissible h).left.red a = g ∧ (Z.atAdmissible h).right.red b = g ∧
      t.Direction m ∧ t.weightTwo v d m (g • X) ∧
      (∀ Y ∈ t.higher v d m, ∃ u : (Z.atAdmissible h).M.H, u • X = g • X + Y) ∧
      ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧ ¬ ringChar k ∣ δ.den ∧
        ∃ h' : t.Admissible (step v m δ) (d + 2 * δ),
          CellClosure (cuts R) e (step v m δ, d + 2 * δ) (v, d) ∧
          Z.tests v d h.1 (((fun y => g • X + y) '' t.higher v d m).indicator (fun _ => 1)) =
            Z.tests (step v m δ) (d + 2 * δ) h'.1
              (({t.project (step v m δ) (d + 2 * δ) v d h'.1 h.1 (g • X)} : Set _).indicator
                (fun _ => 1)) := by
  obtain ⟨g, m, hm, hX, hcoset⟩ := (Z.grading_split h hc).raises hRaise hp hr hx
  obtain ⟨a, ha⟩ := (Z.atAdmissible h).left.onto g
  obtain ⟨b, hb⟩ := (Z.atAdmissible h).right.onto g
  refine ⟨g, a, b, m, ha, hb, hm, hX, ?_, ?_⟩
  · intro Y hY
    obtain ⟨u, hu⟩ := hcoset Y hY
    exact ⟨u * g, (mul_smul u g X).trans hu⟩
  · intro ε hε
    obtain ⟨δ, hδ, hl, ht, h', hcl, he⟩ := Z.nearby_tests v d h m hm ε hε
    exact ⟨δ, hδ, hl, ht, h', hcl, he _ hX⟩

end TameCommonFacets
end Langlands.Endoscopy.Weighted.Facet
