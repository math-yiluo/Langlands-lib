import Langlands.Endoscopy.Global.LocalTests
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Stabilization.Geometric.Admissibility
import Langlands.Global.AdelicLocalCharacterNorm

/-! # Ordinary orbital integrals with a central character -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Stabilization.Geometric Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Global.LocalTestData

variable {F : Type} [Field F] [NumberField F] {v : Place F}

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

local instance pointMeasurable (C : Component (AtPlace F v)) : MeasurableSpace C.points := borel _
local instance pointBorel (C : Component (AtPlace F v)) : BorelSpace C.points := ⟨rfl⟩

variable (A : LocalTestData v)

/-- A strongly regular point on one of the components. -/
abbrev Reg (i : A.I) := {x : (A.C i).points // (A.C i).StronglyRegular x}

/-- The orbit index retains the component label. -/
abbrev Index := Σ i, A.Reg i

/-- Ordinary conjugation is the case of the identity automorphism. -/
def ordinary (i : A.I) := TwistedSpace.ofAut (MulEquiv.refl (A.C i).points)

/-- Full point centralizer. The defining scheme centralizer for `Reg` is a torus. -/
abbrev stabilizer (i : A.I) (s : A.Reg i) := (A.ordinary i).centralizer s.val

/-- Positive square root of the normalized local absolute value of the Weyl discriminant. -/
def weight (i : A.I) (s : A.Reg i) : ℝ :=
  let d := Units.mk0 (weylDiscriminant (A.C i).reductive s.val)
    (weylDiscriminant_ne_zero (A.C i).reductive s.val)
  Real.sqrt ((placeNorm F v (Units.map (AtPlace.equiv F v).toMonoidHom d)).val : ℝ)

theorem weight_pos (i : A.I) (s : A.Reg i) : 0 < A.weight i s := by
  apply Real.sqrt_pos.mpr
  exact NNReal.coe_pos.mpr (pos_of_ne_zero (Units.ne_zero _))

/-- Restrict the function on the indicated component to the orbit. -/
def restrictOrbit (i : A.I) (s : A.Reg i) :
    A.Test →ₗ[ℂ] (LeftQuotient (A.stabilizer i s) → ℂ) where
  toFun f := (A.ordinary i).orbitFunction s.val (f i).val
  map_add' f g := by
    funext q
    induction q using Quotient.inductionOn with | h x => rfl
  map_smul' c f := by
    funext q
    induction q using Quotient.inductionOn with | h x => rfl

theorem restrictOrbit_apply (i : A.I) (s : A.Reg i) (f : A.Test) (x : (A.C i).points) :
    A.restrictOrbit i s f (Quotient.mk _ x) = A.eval i (x⁻¹ * s.val * x) f := rfl

/-- One ambient Haar measure per component and compatible measures on each
full centralizer and quotient, with the actual evaluation and Borel structures. -/
structure Measures where
  topological : ∀ i, IsTopologicalGroup (A.C i).points
  countable : ∀ i, SecondCountableTopology (A.C i).points
  dg : ∀ i, Measure (A.C i).points
  haar : ∀ i, (dg i).IsHaarMeasure
  rightInv : ∀ i, (dg i).IsMulRightInvariant
  orbit : ∀ i, letI := topological i
               letI := countable i
               ∀ s : A.Reg i, OrbitMeasure (dg i) (A.stabilizer i s)

variable {A} (m : A.Measures)

/-- Normalization at a good place. -/
def Measures.VolumeOne : Prop := ∀ i, m.dg i (A.K i : Set (A.C i).points) = 1

/-- Quotient measure fixed by the ambient and centralizer measures. -/
def Measures.quotient (i : A.I) (s : A.Reg i) : Measure (LeftQuotient (A.stabilizer i s)) :=
  letI := m.topological i
  letI := m.countable i
  (m.orbit i s).ν

/-- Convergence of the actual quotient integrals is an analytic input. -/
def Measures.Converges : Prop :=
  ∀ i (s : A.Reg i) (f : A.Test), Integrable (A.restrictOrbit i s f) (m.quotient i s)

variable (h : m.Converges)

/-- The classical orbital integral, with no discriminant. -/
def Measures.classical (h : m.Converges) (p : A.Index) : A.Test →ₗ[ℂ] ℂ :=
  integrateForms (m.quotient p.1 p.2) (A.restrictOrbit p.1 p.2) (h p.1 p.2)

/-- The normalized orbital integral. -/
def Measures.normalized (h : m.Converges) (p : A.Index) : A.Test →ₗ[ℂ] ℂ :=
  (A.weight p.1 p.2 : ℂ) • m.classical h p

/-- The invariant orbital quotient in coordinates on the chosen Haar line. -/
def Measures.tests (h : m.Converges) : Tests.{0,0} where
  Test := A.Test
  haar := measureFrame
  Index := A.Index
  orbital := m.normalized h

theorem Measures.normalized_apply (p : A.Index) (f : A.Test) :
    m.normalized h p f = (A.weight p.1 p.2 : ℂ) * m.classical h p f := rfl

theorem Measures.normalized_eq_iff (p : A.Index) (f g : A.Test) :
    m.normalized h p f = m.normalized h p g ↔ m.classical h p f = m.classical h p g := by
  rw [m.normalized_apply, m.normalized_apply]
  exact mul_right_inj' (Complex.ofReal_ne_zero.mpr (A.weight_pos p.1 p.2).ne')

/-- Rescaling the quotient measure by `c` multiplies the normalized integral by `c`. -/
theorem Measures.normalized_rescale (n : A.Measures) (k : n.Converges)
    (p : A.Index) (c : ℝ≥0)
    (hc : n.quotient p.1 p.2 = (c : ENNReal) • m.quotient p.1 p.2) (f : A.Test) :
    n.normalized k p f = (c : ℂ) * m.normalized h p f := by
  rw [n.normalized_apply, m.normalized_apply]
  change _ * (∫ q, A.restrictOrbit p.1 p.2 f q ∂n.quotient p.1 p.2) =
    _ * (_ * ∫ q, A.restrictOrbit p.1 p.2 f q ∂m.quotient p.1 p.2)
  rw [hc, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, mul_left_comm]

/-- Compatibility under rational conjugation and multiplication by a central point.
If `t = z x⁻¹ s x`, the quotient map used in the comparison sends `[y]` to `[x⁻¹ y]`. -/
def Measures.Coherent : Prop :=
  ∀ i (s t : A.Reg i) (z x : (A.C i).points), (∀ y, Commute z y) →
    z * (x⁻¹ * s.val * x) = t.val →
    ∃ e : LeftQuotient (A.stabilizer i s) ≃ᵐ LeftQuotient (A.stabilizer i t),
      MeasurePreserving e (m.quotient i s) (m.quotient i t) ∧
        ∀ y, e (Quotient.mk _ y) = Quotient.mk _ (x⁻¹ * y)

theorem Measures.classical_translate (hc : m.Coherent) {i : A.I} {s t : A.Reg i}
    (z x : (A.C i).points) (hz : ∀ y, Commute z y)
    (he : z * (x⁻¹ * s.val * x) = t.val)
    (f g : A.Test) (hf : ∀ y, A.eval i y g = A.eval i (z * y) f) :
    m.classical h ⟨i, t⟩ f = m.classical h ⟨i, s⟩ g := by
  obtain ⟨e, hp, eq⟩ := hc i s t z x hz he
  change (∫ q, A.restrictOrbit i t f q ∂m.quotient i t) =
    ∫ q, A.restrictOrbit i s g q ∂m.quotient i s
  rw [← hp.integral_comp' (A.restrictOrbit i t f)]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h y =>
    rw [eq, restrictOrbit_apply, restrictOrbit_apply, hf, ← he]
    congr 2
    rw [← mul_assoc _ z, ← (hz _).eq]
    group

theorem Measures.classical_conj (hc : m.Coherent) {i : A.I} {s t : A.Reg i}
    (x : (A.C i).points) (hx : x⁻¹ * s.val * x = t.val) :
    m.classical h ⟨i, t⟩ = m.classical h ⟨i, s⟩ := by
  ext f
  exact m.classical_translate h hc 1 x (fun _ => Commute.one_left _) (by rwa [one_mul])
    f f (by simp)

theorem Measures.classical_central (hc : m.Coherent) {i : A.I} {s t : A.Reg i}
    (z : A.Z) (hz : A.embed i z * s.val = t.val) (f : A.Test) :
    m.classical h ⟨i, t⟩ f = ((A.χ z)⁻¹ : ℂˣ).val * m.classical h ⟨i, s⟩ f := by
  rw [← smul_eq_mul, ← map_smul]
  exact m.classical_translate h hc (A.embed i z) 1 (A.central i z) (by simpa using hz)
    f _ (fun y => by rw [map_smul, eval_central, smul_eq_mul])

/-- Representatives in an ordinary geometric conjugacy class. In the stable
application the group upstairs has one component. -/
structure Representatives (i : A.I) (s : A.Reg i) where
  reps : Finset (A.Reg i)
  stable : ∀ r ∈ reps, geometricConjugate (Iso.refl (A.C i).G) s.val r.val
  covers : ∀ y, geometricConjugate (Iso.refl (A.C i).G) s.val y →
    ∃ r ∈ reps, ∃ x : (A.C i).points, x⁻¹ * r.val * x = y
  unique : ∀ r ∈ reps, ∀ t ∈ reps, ∀ x : (A.C i).points, x⁻¹ * r.val * x = t.val → r = t

/-- The stable classical integral is the finite sum over rational orbits. -/
def Measures.stableClassical (h : m.Converges) {i : A.I} {s : A.Reg i}
    (R : Representatives i s) : A.Test →ₗ[ℂ] ℂ :=
  ∑ r ∈ R.reps, m.classical h ⟨i, r⟩

/-- The stable integral in Arthur's normalization. -/
def Measures.stable (h : m.Converges) {i : A.I} {s : A.Reg i}
    (R : Representatives i s) : A.Test →ₗ[ℂ] ℂ :=
  (A.weight i s : ℂ) • m.stableClassical h R

theorem Measures.stable_independent (hc : m.Coherent) {i : A.I} {s : A.Reg i}
    (R S : Representatives i s) : m.stable h R = m.stable h S := by
  unfold stable
  congr 1
  have cover := fun r hr => S.covers _ (R.stable r hr)
  choose b hb x hx using cover
  apply Finset.sum_bij b hb
  · intro a ha c hcr eq
    apply R.unique a ha c hcr ((x a ha)⁻¹ * x c hcr)
    rw [← hx a ha, eq, ← hx c hcr]
    group
  · intro t ht
    obtain ⟨a, ha, y, hy⟩ := R.covers _ (S.stable t ht)
    refine ⟨a, ha, S.unique _ (hb a ha) _ ht (x a ha * y) ?_⟩
    rw [← hy, ← hx a ha]
    group
  · intro r hr
    exact m.classical_conj h hc (x r hr) (hx r hr)

/-- Stable orbital quotient for the auxiliary group. -/
def Measures.stableTests (h : m.Converges) (R : ∀ i (s : A.Reg i), Representatives i s) :
    Tests.{0,0} where
  Test := A.Test
  haar := measureFrame
  Index := A.Index
  orbital p := m.stable h (R p.1 p.2)

end Langlands.Endoscopy.Global.LocalTestData
