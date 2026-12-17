import Langlands.Endoscopy.ECR.Relations
import Langlands.HarmonicAnalysis.Distribution.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Regular terms for the principal twisted transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Filter ECR
open scoped Topology

universe u v w i g r o t a l h x y k j

/-- Realizations of the two tests in ECR1, in a chart on the twisted component
and on the connected classical group. -/
structure PrincipalTests {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : Parameter.{u,v,w,i} C} (L : Principal.{u,v,w,i,g,r,t,a} S P)
    (G : Type l) (H : Type h) [TopologicalSpace G] [TopologicalSpace H] where
  twist : SchwartzBruhat G → {f : L.Coset → ℂ // L.test f}
  connected : SchwartzBruhat H → S.ConnectedTest P.group

namespace PrincipalTests
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : Parameter.{u,v,w,i} C} {L : Principal.{u,v,w,i,g,r,t,a} S P}
    {G : Type l} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    (R : PrincipalTests L G H)

def Matches (f : SchwartzBruhat G) (h : SchwartzBruhat H) : Prop :=
  L.matching L.principal (R.twist f) (R.connected h)

/-- Identify each side separately on tests of the comparison. This permits
restriction of the connected character comparison to the allowed transfers. -/
def Realizes (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    (D : Distribution G) (T : Distribution H) : Prop :=
  (∀ f, L.extendedTheta (R.twist f) = D f) ∧
  ∀ f h, R.Matches f h → S.connectedValue P packet (R.connected h) = T h

end PrincipalTests

/-- A normalized sequence of group tests for each Lie algebra test, and
the Fourier transforms of the regular orbital integrals. -/
structure RegularChart (G : Type l) (X : Type x) (O : Type k)
    [TopologicalSpace G] [TopologicalSpace X] where
  chart : ℕ → SchwartzBruhat X → SchwartzBruhat G
  regular : O → Distribution X

namespace RegularChart
variable {G : Type l} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    {X : Type x} {Y : Type y} [TopologicalSpace X] [TopologicalSpace Y]
    {O : Type k} {J : Type j} (A : RegularChart G X O) (B : RegularChart H Y J)

/-- The distribution remaining after contraction and removal of the common
regular homogeneity. -/
def HasLimit [Fintype O] (D : Distribution G) (c : O → ℂ) : Prop :=
  ∀ x, Tendsto (fun n => D (A.chart n x)) atTop (𝓝 (∑ r, c r * A.regular r x))

/-- Transitivity on regular orbits, with adjoint differences transferring
from the zero test. -/
def AdjointTests (M : SchwartzBruhat G → SchwartzBruhat H → Prop) : Prop :=
  ∀ r s : J, ∃ (e : Equiv.Perm J) (τ : SchwartzBruhat Y → SchwartzBruhat Y),
    e r = s ∧ (∀ j y, B.regular j (τ y) = B.regular (e j) y) ∧
    ∀ y, ∀ᶠ n in atTop, M 0 (B.chart n (τ y) - B.chart n y)

/-- Transfer in the normalized charts, with a common measure factor `d`,
a descent constant `z` and the phase `a` of each regular orbit. -/
def Transfers [Fintype O] [Fintype J] (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (d : ℝ) (z : ℂ) (a : O → ℂ) : Prop :=
  0 < d ∧ ‖z‖ = 1 ∧ (∀ r, ‖a r‖ = 1) ∧
  ∀ x, ∃ y, (∀ᶠ n in atTop, M (A.chart n x) (B.chart n y)) ∧
    (∑ j, B.regular j y) = z * d * ∑ r, a r * A.regular r x

end RegularChart

/-- Regular coefficient comparison for the principal identity, in the
normalizations of Varma's proof of Theorem 6.15. -/
def PrincipalRegularStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (L : Principal.{u,v,w,i,g,r,t,a} S P)
    {G : Type l} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    (R : PrincipalTests L G H) (D : Distribution G) (T : Distribution H)
    {X : Type x} {Y : Type y} [TopologicalSpace X] [TopologicalSpace Y]
    {O : Type k} [Fintype O] {J : Type j} [Fintype J]
    (A : RegularChart G X O) (B : RegularChart H Y J)
    (c : O → ℂ) (b : J → ℂ) (d : ℝ) (z : ℂ) (a : O → ℂ),
    R.Realizes packet D T → ECR1Statement packet L →
    A.HasLimit D c → B.HasLimit T b →
    LinearIndependent ℂ A.regular → LinearIndependent ℂ B.regular →
    B.AdjointTests R.Matches → A.Transfers B R.Matches d z a →
    ∀ j, (∀ r, c r = b j * (z * d) * a r) ∧ ((∃ r, ‖c r‖ = d) → ‖b j‖ = 1)

end Langlands.Endoscopy.Generic
