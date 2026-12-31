import Langlands.Stabilization.Local.Archimedean.RealEpsilonCenter
import Langlands.Stabilization.Local.Archimedean.RealJumpCancellation

/-! # Local cuspidal orbital representatives for the real defect (IX.8.2) -/

noncomputable section
open Classical Finset Metric Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
open scoped Topology ContDiff
namespace Langlands.Stabilization.Local.Archimedean

universe w r k l p z x b y u a j t v i
namespace RealKData
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {p : D.K}

namespace Torus
variable (T : D.Torus Z p)

/-- Root data in the elliptic case. `positive` consists of the real forms
`iα` for the positive imaginary roots of the Levi centralizer. -/
structure Arrangement where
  roots : Finset (T.Space →ₗ[ℝ] ℂ)
  cut : RegularCut T.reg roots
  outside : Finset (T.Space →ₗ[ℝ] ℂ)
  positive : Finset (Module.Dual ℝ T.Space)
  walls : Set (RealWall T.n)

variable {T} (B : T.Arrangement)

def Arrangement.delta (X : T.Space) : ℂ := ∏ α ∈ B.positive, (Real.sign (α X) : ℂ)

def Arrangement.Extends (g : T.Space → ℂ) (Y : T.Space) : Prop :=
  ∃ U, IsOpen U ∧ Y ∈ U ∧ ∃ h : T.Space → ℂ, ContDiffOn ℝ ∞ h U ∧
    Set.EqOn h (fun X => B.delta X * g X) (U ∩ T.domain)

/-- The local version of (4) on the equisingular set. -/
def Arrangement.OffWalls (g : T.Space → ℂ) : Prop :=
  ∀ Y ∈ ball (0 : T.Space) 1, (∀ α ∈ B.outside, α Y ≠ 0) → B.Extends g Y

/-- Analytic continuation across the root arrangement for arbitrary functions
with bounded derivatives and matching one-sided derivatives at simple real walls. -/
def Arrangement.Patching : Prop :=
  ∀ g : T.Space → ℂ, ContDiffOn ℝ ∞ g T.domain → B.OffWalls g →
    (∀ U, ∃ c : ℝ, ∀ X ∈ ball 0 1 ∩ T.reg, ‖constantCoefficientOperator U g X‖ ≤ c) →
    (∀ W ∈ B.walls, W.Matches g) → B.Extends g 0

/-- Two jump formulas, smoothness off the wall and induction at the larger Levi
in both Cartans. -/
def Arrangement.Jumps : Prop :=
  ∀ f, ∀ W ∈ B.walls, ∃ (s t : Set T.Space) (L L' K K' : T.Space → ℂ),
    IsOpen s ∧ IsOpen t ∧ (∀ᶠ r in 𝓝[≠] (0 : ℝ), W.line r ∈ s) ∧
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r • W.Hc ∈ t) ∧
    W.Jump (T.ordinary f) L K ∧ W.Jump (T.endoscopic f) L' K' ∧
    ContDiffOn ℝ ∞ (W.modified (T.ordinary f) L) s ∧
    ContDiffOn ℝ ∞ (W.modified (T.endoscopic f) L') s ∧
    Set.EqOn L' L s ∧ Set.EqOn K' K t

/-- The finite generation input and the bound (5), with exponent allowed to
vary with the operator. -/
def Arrangement.Growth : Prop :=
  (∃ (m : ℕ) (U : Fin m → MvPolynomial (Fin T.n) ℂ),
    ∀ P, ∃ zs : Fin m → Z, P = ∑ i, U i * T.hc (zs i)) ∧
  ∀ P, ∃ N : ℕ, ∀ f, IsBoundedWithExponent (closedBall 0 1) T.reg B.roots N
    (constantCoefficientOperator P (T.difference f))

/-- Signed regularity from equisingular extension, bounds, differential
equations, jumps and the analytic patching criterion. -/
def Arrangement.Inputs (act : Z → Module.End ℂ C.Q) : Prop :=
  T.Equations act ∧ B.Growth ∧ (∀ f, B.OffWalls (T.difference f)) ∧ B.Jumps ∧ B.Patching

/-- Nonelliptic descent with common coefficients and equality on proper groups. -/
def Descent (T : D.Torus Z p) : Prop :=
  ∀ X ∈ T.domain, ∃ (m : ℕ) (d : Fin m → ℂ) (I J : Fin m → C.Q → ℂ),
    (∀ i f, J i f = I i f) ∧ (∀ f, T.ordinary f X = ∑ i, d i * I i f) ∧
    ∀ f, T.endoscopic f X = ∑ i, d i * J i f

end Torus

/-- Tori through a semisimple point, with transported chart points and
character factor for the centralizer action. -/
structure Atlas (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W) (Z : Type v) (p : D.K) where
  I : Type i
  T : I → D.Torus Z p
  move : ∀ i j, (T i).Space → (T j).Space → ℂ → Prop
  elliptic : Set I
  B : ∀ i ∈ elliptic, (T i).Arrangement

namespace Atlas
variable (H : D.Atlas Z p) (S : D.Locus) (pt : S.ss p)

def Covariant (g : ∀ i, (H.T i).Space → ℂ) : Prop :=
  ∀ i j, ∀ X ∈ (H.T i).domain, ∀ Y ∈ (H.T j).domain, ∀ c,
    H.move i j X Y c → g j Y = c * g i X

/-- Bouaziz–Shelstad reconstruction in chart coordinates, for a general
family satisfying (1), (2) and (3), with extension to the other components. -/
def Reconstruction (S : D.Locus) : Prop :=
  ∀ g : ∀ i, (H.T i).Space → ℂ, H.Covariant g →
    (∀ i ∉ H.elliptic, ∀ X ∈ (H.T i).domain, g i X = 0) →
    (∀ i, ∀ hi : i ∈ H.elliptic, (H.B i hi).Extends (g i) 0) →
    ∃ q, D.FullCompact q ∧ S.Cusp q ∧ ∀ i, ∃ V ∈ 𝓝 (0 : (H.T i).Space),
      Set.EqOn ((H.T i).value q) (g i) (V ∩ (H.T i).domain)

/-- Local coverage, allowing a change of measure and conjugacy factor on an
orbital generator. The same scalar transports the three orbital evaluations. -/
def Covers (S : D.Locus) (pt : S.ss p) : Prop :=
  ∀ V : ∀ i, Set (H.T i).Space, (∀ i, V i ∈ 𝓝 0) →
    ∃ U, IsOpen U ∧ pt.val ∈ U ∧ ∀ δ ∈ (D.chart p).regular,
      ¬ (D.O p).M.Avoids δ U → ∀ d, D.transfer d = (D.chart p).embed δ →
      ∃ i, ∃ X ∈ V i ∩ (H.T i).domain, ∃ c : ℂ,
        (∀ q, (D.chart p).eval δ q = c * (H.T i).value q X) ∧
        (∀ f, D.S.ordinary (D.transfer d) f = c * (H.T i).ordinary f X) ∧
        ∀ f, ∑ e, (D.P e).invariant (D.R e) (d e) f = c * (H.T i).endoscopic f X

def Inputs (S : D.Locus) (pt : S.ss p) (act : Z → Module.End ℂ C.Q) : Prop :=
  H.Covers S pt ∧ H.Reconstruction S ∧
  (∀ f, H.Covariant (fun i => (H.T i).ordinary f)) ∧
  (∀ f, H.Covariant (fun i => (H.T i).endoscopic f)) ∧
  (∀ i ∉ H.elliptic, (H.T i).Descent) ∧ ∀ i, ∀ hi : i ∈ H.elliptic, (H.B i hi).Inputs act

end Atlas
end RealKData

/-- IX.8.2, the signed extension and local orbital representative on regular
component generators for the input space used in IX.8.3. -/
def RealLocalDefectStatement : Prop :=
  RealEpsilonCenterStatement.{w,r,k,l,p,z,x,b,y,u,a,j,t,v} →
  DefectDerivativeBoundStatement.{v,0} → RealJumpCancellationStatement →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W) {Z : Type v}
    (act : Z → Module.End ℂ C.Q),
    (∀ p (T : D.Torus Z p) (B : T.Arrangement), B.Inputs act →
      ∀ f, B.Extends (T.difference f) 0) ∧
    ∀ S : D.Locus, (∀ p (pt : S.ss p),
      ∃ H : RealKData.Atlas.{w,r,k,l,p,z,x,b,y,u,a,j,t,v,i} D Z p, H.Inputs S pt act) →
      S.LocalRepresentatives

end Langlands.Stabilization.Local.Archimedean
