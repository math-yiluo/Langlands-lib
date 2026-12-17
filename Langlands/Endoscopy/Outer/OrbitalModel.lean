import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.Classical.EvenOrthogonal
import Langlands.Endoscopy.Classical.SplitBC
import Langlands.Endoscopy.Outer.PinnedPhaseStatement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Basic

/-! # Orbital matching on the negative component of an even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis
open scoped ENNReal _root_.Matrix

universe g

variable {F : Type g} [NontriviallyNormedField F]

/-- Lie algebra of a matrix isometry group, in the defining representation. -/
def skewSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι F) :
    Submodule F (Matrix ι ι F) where
  carrier := {A | Aᵀ * J + J * A = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y h k
    change Xᵀ * J + J * X = 0 at h
    change Yᵀ * J + J * Y = 0 at k
    change (X + Y)ᵀ * J + J * (X + Y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add, add_add_add_comm, h, k, add_zero]
  smul_mem' := by
    intro a X h
    change Xᵀ * J + J * X = 0 at h
    change (a • X)ᵀ * J + J * (a • X) = 0
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]

/-- The adjoint map is specified by conjugation on the matrix Lie algebra. -/
structure Adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (L : LocalGroup.{g})
    (J : Matrix ι ι F) (std : L.X → Matrix ι ι F) where
  act : L.X → Module.End F (skewSpace J)
  matrix : ∀ x A, (act x A).val = std x * A.val * std x⁻¹

/-- Absolute discriminant when the dimension of the fixed space is `r`. -/
def Adjoint.disc {ι : Type*} [Fintype ι] [DecidableEq ι] {L : LocalGroup.{g}}
    {J : Matrix ι ι F} {std : L.X → Matrix ι ι F} (A : Adjoint L J std)
    (r : ℕ) (x : L.X) : ℝ :=
  ‖((A.act x).charpoly / (Polynomial.X - 1) ^ r).eval 1‖

variable (L : LocalGroup.{g})

/-- Full stabilizer inside the group acting by conjugation. -/
def stabilizer (x : L.X) : Subgroup L.X :=
  L.identity.toSubgroup ⊓ Subgroup.centralizer {x}

/-- A measure on representatives of left cosets `gH`, with the
quotient integration formula for the Haar measure restricted to the
algebraic identity component. -/
structure OrbitMeasure (x : L.X) where
  dh : Measure (stabilizer L x)
  haar : dh.IsHaarMeasure
  dg : Measure L.X
  component : ∀ᵐ g ∂dg, g ∈ L.identity
  quotient : ∀ f : L.X → ℝ≥0∞, Measurable f →
    (∫⁻ g in (L.identity : Set L.X), f g ∂L.haar) =
      ∫⁻ g, ∫⁻ h, f (g * h.val) ∂dh ∂dg

variable {L}

def OrbitMeasure.integral {x : L.X} (μ : OrbitMeasure L x) (f : L.X → ℂ) : ℂ :=
  ∫ g, f (g * x * g⁻¹) ∂μ.dg

/-- One representative per rational conjugacy class in the indicated fiber. -/
structure Fiber (L : LocalGroup.{g}) (p : L.X → Prop) where
  reps : Finset L.X
  related : ∀ x ∈ reps, p x
  complete : ∀ x, p x → ∃! y, y ∈ reps ∧ ∃ g ∈ L.identity, g * x * g⁻¹ = y
  measure : ∀ x ∈ reps, OrbitMeasure L x
  integrable : ∀ x (h : x ∈ reps) (f : SchwartzBruhat L.X),
    Integrable (fun g => f (g * x * g⁻¹)) (measure x h).dg

def Fiber.sum {p : L.X → Prop} (C : Fiber L p) (weight : L.X → ℂ)
    (f : L.X → ℂ) : ℂ :=
  ∑ x ∈ C.reps.attach, weight x.val * (C.measure x.val x.property).integral f

variable {a b : ℕ} {d : Fˣ} {H K : LocalGroup.{g}}

/-- Realization of the three groups of local points in standard coordinates. -/
structure Matrices (a b : ℕ) (d : Fˣ) (L H K : LocalGroup.{g}) where
  src : L.X ≃* EvenOrthogonal.full (a + b) d
  pos : H.X ≃* SplitBC.points .sp a F
  neg : K.X ≃* SplitBC.points .sp b F
  src_component : ∀ x, x ∈ L.identity ↔ src x ∈ EvenOrthogonal.special (a + b) d
  pos_component : ∀ x, x ∈ H.identity
  neg_component : ∀ x, x ∈ K.identity
  src_top : Topology.IsEmbedding (fun x => EvenOrthogonal.matrix (src x))
  pos_top : Topology.IsEmbedding (fun x => (pos x).val.val)
  neg_top : Topology.IsEmbedding (fun x => (neg x).val.val)

namespace Matrices

variable (M : Matrices a b d L H K)

def source (x : L.X) := EvenOrthogonal.matrix (M.src x)
def plus (x : H.X) := (M.pos x).val.val
def minus (x : K.X) := (M.neg x).val.val

def epsilon : L.X := M.src.symm (EvenOrthogonal.epsilon (a + b) d)

def normPolynomial (p : H.X × K.X) : Polynomial F :=
  (Polynomial.X - 1) * (Polynomial.X + 1) *
    (M.plus p.1).charpoly * (M.minus p.2).charpoly

abbrev Regular := {p : H.X × K.X // Squarefree (M.normPolynomial p)}

def IsNorm (t : M.Regular) (x : L.X) : Prop :=
  x ∉ L.identity ∧ (M.source x).charpoly = M.normPolynomial t.val

/-- In the centralizer of a regular element, being the identity on the
two exceptional lines cuts out the torus. -/
def fixedLines (x : L.X) : Set (stabilizer L x) :=
  {u | ∀ v, M.source x *ᵥ v = v ∨ M.source x *ᵥ v = -v → M.source u.val *ᵥ v = v}

/-- The same polynomial acts on the common eigenlines of the two sides.
Interpolation at the two exceptional eigenvalues fixes the lift. -/
def TorusMeasures (x : L.X) (y : H.X) (z : K.X)
    (μ : OrbitMeasure L x) (ν : OrbitMeasure H y) (ρ : OrbitMeasure K z) : Prop :=
  ∃ j : stabilizer H y × stabilizer K z →* stabilizer L x,
    Measurable j ∧ Function.Injective j ∧ Set.range j = M.fixedLines x ∧
    (∀ u, ∃ P : Polynomial F, P.eval 1 = 1 ∧ P.eval (-1) = 1 ∧
      Polynomial.aeval (M.plus y) P = M.plus u.1.val ∧
      Polynomial.aeval (M.minus z) P = M.minus u.2.val ∧
      Polynomial.aeval (M.source x) P = M.source (j u).val) ∧
    Measure.map j (ν.dh.prod ρ.dh) = μ.dh.restrict (M.fixedLines x)

/-- Stable sums on both factors and the twisted rational classes over a
regular pair. The transfer factor is used only at norms. -/
structure OrbitalData where
  factor : WhittakerFactors M.Regular L.X
  srcAd : Adjoint L (EvenOrthogonal.gram (a + b) d) M.source
  posAd : Adjoint H (SplitBC.gram .sp a F) M.plus
  negAd : Adjoint K (SplitBC.gram .sp b F) M.minus
  src : ∀ t, Fiber L (M.IsNorm t)
  pos : ∀ t : M.Regular, Fiber H (fun y => (M.plus y).charpoly = (M.plus t.val.1).charpoly)
  neg : ∀ t : M.Regular, Fiber K (fun z => (M.minus z).charpoly = (M.minus t.val.2).charpoly)
  compatible : ∀ t x (hx : x ∈ (src t).reps) y (hy : y ∈ (pos t).reps)
    z (hz : z ∈ (neg t).reps), M.TorusMeasures x y z
      ((src t).measure x hx) ((pos t).measure y hy) ((neg t).measure z hz)

namespace OrbitalData

variable {M} (O : M.OrbitalData)

def twisted (t : M.Regular) (f : L.X → ℂ) : ℂ :=
  (O.src t).sum (fun x => O.factor.weight t x *
    (Real.sqrt (O.srcAd.disc (a + b) x) : ℂ) * (Real.sqrt ‖(2 : F)‖ : ℂ)) f

def positive (t : M.Regular) (f : H.X → ℂ) : ℂ :=
  (O.pos t).sum (fun x => (Real.sqrt (O.posAd.disc a x) : ℂ)) f

def negative (t : M.Regular) (f : K.X → ℂ) : ℂ :=
  (O.neg t).sum (fun x => (Real.sqrt (O.negAd.disc b x) : ℂ)) f

def Matches (f : L.X → ℂ) (g : H.X → ℂ) (h : K.X → ℂ) : Prop :=
  ∀ t, O.twisted t f = O.positive t g * O.negative t h

end OrbitalData
end Matrices
end Langlands.Endoscopy.Outer
