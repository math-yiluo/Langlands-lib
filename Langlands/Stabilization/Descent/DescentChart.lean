import Langlands.Endoscopy.Principal.TorusComplex
import Langlands.Endoscopy.Data.LocalizationOut

/-! # Descent parameters and torus equivalence in MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Principal

universe u v i

/-- The two torus quotients of VII.6.4 in a common matrix realization.
The matrix `r w` incorporates the ambient Weil action. -/
structure DescentChart {W : Type u} [Group W] [TopologicalSpace W]
    (L : TwistedMatrixLGroup W) where
  T : Type
  A : Type
  B : Type
  [groupT : CommGroup T]
  [groupA : CommGroup A]
  [groupB : CommGroup B]
  [topA : TopologicalSpace A]
  C : TorusComplex W A B
  continuous : ∀ f, C.regular f ↔ Continuous f
  j : T →* ComplexGL L.n
  faithful : Function.Injective j
  dual : ∀ x, j x ∈ L.dual
  θ : MulAut T
  twist : ∀ x, j (θ x) = L.twist * j x * L.twist⁻¹
  σ : W →* MulAut T
  r : W →ₜ* ComplexGL L.n
  above : ∀ w, (r w, w) ∈ L.group
  action : ∀ w x, j (σ w x) = r w * j x * (r w)⁻¹
  fixed : ∀ w, L.twist * r w = r w * L.twist
  q : T →* A
  p : T →* B
  ontoQ : Function.Surjective q
  ontoP : Function.Surjective p
  kerQ : ∀ x, q x = 1 ↔ j x ∈
    connectedComponentIn {y | y ∈ j.range ∧ L.twist * y = y * L.twist} 1
  kerP : ∀ x, p x = 1 ↔ j x ∈ center L.toMatrixLGroup
  actQ : ∀ w x, q (σ w x) = C.act₀ w (q x)
  actP : ∀ w x, p (σ w x) = C.act₁ w (p x)
  differential : ∀ x, C.d (q x) = p (x * (θ x)⁻¹)

attribute [instance] DescentChart.groupT DescentChart.groupA DescentChart.groupB DescentChart.topA

namespace DescentChart

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {ι : Type i} {Wv : ι → Type v} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {a : W → ComplexGL L.n} {f : ∀ i, Wv i →ₜ* W}

/-- Cochains attached to a global datum. No cocycle law is imposed on `t`.
The intersection hypothesis expresses the maximal torus condition in the endoscopic dual. -/
structure Presentation (R : DescentChart L) (D : GlobalEndoscopicDatum L a f) where
  s : R.T
  t : W → R.T
  twisted : D.datum.s = R.j s * L.twist
  lifts : ∀ w, ((R.j (t w))⁻¹ * R.r w, w) ∈ D.datum.group
  regular : Continuous (R.q ∘ t)
  intersection : ∀ x, R.j x ∈ D.datum.dual → R.q x = 1

/-- The representative before passing to cohomology. -/
def Presentation.pair {R : DescentChart L} {D : GlobalEndoscopicDatum L a f}
    (d : R.Presentation D) : (W → R.A) × R.B := (R.q ∘ d.t, R.p d.s)

end DescentChart

/-- Cycle equations and exact comparison of the coboundary action with equivalence
of the entire global subgroups and twisted elements. -/
def DescentChartStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {ι : Type i} {Wv : ι → Type v} [∀ k, Group (Wv k)] [∀ k, TopologicalSpace (Wv k)]
    {a : W → ComplexGL L.n} {f : ∀ k, Wv k →ₜ* W} (R : DescentChart L)
    (D : GlobalEndoscopicDatum L a f) (d : R.Presentation D),
    R.C.IsCycle d.pair ∧ ∀ (E : GlobalEndoscopicDatum L a f) (e : R.Presentation E),
      (∀ x, D.IsEquivalence E (R.j x) ↔ e.pair = d.pair * R.C.boundary (R.q x)) ∧
      ((∃ x, D.IsEquivalence E (R.j x)) ↔ ∃ b, e.pair = d.pair * R.C.boundary b)

end Langlands.Stabilization.Descent
