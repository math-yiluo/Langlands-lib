import Langlands.Endoscopy.Global.PlaceMatching
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.TraceFormula.TwistedOrbital

/-! # Factorizable tests and orbital integrals for adelic transfer -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.TransferFactor.Global.Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {A B : PlaceTests F} {S : Finset (Place F)}

/-- Local smooth tests with the spherical unit away from the finite set `S`. -/
structure ProductTest (A : PlaceTests F) (S : Finset (Place F)) where
  factor : ∀ v, (A v).Test
  unit : ∀ v, v ∉ S → (A v).IsUnitTest (factor v)

/-- Extend the chosen local transfers at `S` by the canonical hyperspecial units. -/
def adelicTransfer (b : B.Target) (good : b.GoodOutside S)
    (arch : ∀ w, Sum.inl w ∈ S) (g : ∀ v ∈ S, (B v).Test) : ProductTest B S where
  factor v := if h : v ∈ S then g v h else match v with
    | .inl _ => 0
    | .inr p => B.unit (some p)
  unit := by
    rintro (w | p) h
    · exact (h (arch w)).elim
    · rw [dite_eq_right h]
      exact B.unit_spec (good p h).1

/-- Restricted tensor product with the archimedean factors grouped into one block. -/
def ProductTest.tensor (f : ProductTest A S) : A.Test S :=
  Langlands.RestrictedTensor.of ℂ A.Local (blocks S) A.unit ⟨blocks S, le_rfl⟩
    (PlaceTests.pureAt S f.factor)

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Single-group coordinates on the ordinary local test spaces. The central
character group is trivial. Adelic points lie in the levels almost everywhere. -/
structure Coordinates (G : GroupScheme (Spec (CommRingCat.of F))) (A : PlaceTests F) where
  single : ∀ v, Subsingleton (A v).I
  trivial : ∀ v, Subsingleton (A v).Z
  i : ∀ v, (A v).I
  toLocal : ∀ v j, PlaceGroupPoints F G v ≃* ((A v).C j).points
  integral : ∀ x : AdelicGroupPoints F G, ∀ᶠ v in cofinite,
    toLocal v (i v) (AdelicGroupPoints.atPlace F G v x) ∈ (A v).K (i v)

/-- Pointwise realization of the pure tensor on the adelic group. -/
def ProductTest.value (f : ProductTest A S) (c : Coordinates G A) (x : AdelicGroupPoints F G) : ℂ :=
  ∏ᶠ v, (A v).eval (c.i v) (c.toLocal v (c.i v) (AdelicGroupPoints.atPlace F G v x)) (f.factor v)

/-- The product defining `value` has only finitely many factors different from one. -/
theorem ProductTest.finite (f : ProductTest A S) (c : Coordinates G A)
    (x : AdelicGroupPoints F G) :
    (fun v => (A v).eval (c.i v) (c.toLocal v (c.i v) (AdelicGroupPoints.atPlace F G v x))
      (f.factor v)).HasFiniteMulSupport := by
  have h : ∀ᶠ v in cofinite, (A v).eval (c.i v)
      (c.toLocal v (c.i v) (AdelicGroupPoints.atPlace F G v x)) (f.factor v) = 1 := by
    filter_upwards [S.eventually_cofinite_notMem, c.integral x] with v hv hx
    exact (f.unit v hv (c.i v)).1 _ hx
  exact eventually_cofinite.mp h

/-- Pull back a regular point to the completion of the given global group. -/
def Coordinates.point (c : Coordinates G A) (v : Place F) (j : (A v).Index) :
    PlaceGroupPoints F G v := (c.toLocal v j.1).symm j.2.val

/-- Representatives of global classes with their local class labels. -/
structure Classes (G : GroupScheme (Spec (CommRingCat.of F)))
    (locus : Set (AdelicGroupPoints F G)) {I : Place F → Type}
    (s : ∀ v, Finset (I v)) (point : ∀ v, I v → PlaceGroupPoints F G v) where
  reps : Set (AdelicGroupPoints F G)
  mem : reps ⊆ locus
  covers : ∀ x ∈ locus, ∃ y ∈ reps, IsConj x y
  unique : ∀ x y : reps, IsConj x.val y.val → x = y
  index : ∀ v, reps → ↥(s v)
  spec : ∀ v (x : reps) (i : ↥(s v)), index v x = i ↔
    IsConj (AdelicGroupPoints.atPlace F G v x) (point v i)

variable {locus : Set (AdelicGroupPoints F G)} {I : Place F → Type}
  {s : ∀ v, Finset (I v)} {point : ∀ v, I v → PlaceGroupPoints F G v}

/-- The local image criterion and determination of an adelic conjugacy class
by its local classes. -/
def Classes.LocalGlobal (C : Classes G locus s point) : Prop :=
  (∀ x : AdelicGroupPoints F G,
    (∀ v, ∃ i : ↥(s v), IsConj (AdelicGroupPoints.atPlace F G v x) (point v i)) → x ∈ locus) ∧
  ∀ x y : C.reps, (∀ v, IsConj (AdelicGroupPoints.atPlace F G v x)
    (AdelicGroupPoints.atPlace F G v y)) → IsConj x.val y.val

/-- At almost all places only the local class of a fixed adelic representative
can contribute to the orbital integral. -/
def Classes.UnitSupport (C : Classes G locus s point) (w : ∀ v, I v → ℂ) : Prop :=
  ∃ x : C.reps, ∀ᶠ v in cofinite, ∀ j : ↥(s v), j ≠ C.index v x → w v j = 0

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Ambient Haar measure and compatible quotient and centralizer measures. -/
structure Measures (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] where
  dg : Measure (AdelicGroupPoints F G)
  haar : dg.IsHaarMeasure
  rightInv : dg.IsMulRightInvariant
  orbit : ∀ x, OrbitMeasure dg (twistedCentralizer (MonoidHom.id _) x)

/-- The ordinary adelic integral on `G_x(𝔸) ∖ G(𝔸)` with no discriminant weight. -/
def Measures.phi (m : Measures G) (f : AdelicGroupPoints F G → ℂ) (x : AdelicGroupPoints F G) : ℂ :=
  orbitalIntegral x (m.orbit x).ν f

/-- Integrability and factorization for individual orbits, before class summation. -/
def Classes.OrbitalProduct (C : Classes G locus s point) (m : Measures G)
    (f : AdelicGroupPoints F G → ℂ) (w : ∀ v, I v → ℂ) : Prop :=
  ∀ x : C.reps,
    Integrable (twistedOrbitFunction (MonoidHom.id _) x.val f) (m.orbit x).ν ∧
      HasProd (fun v => w v (C.index v x)) (m.phi f x)

end Langlands.Endoscopy.TransferFactor.Global.Adelic
