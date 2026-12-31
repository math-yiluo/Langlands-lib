import Langlands.Stabilization.Local.Archimedean.RealEpsilon
import Langlands.Stabilization.Local.Archimedean.DefectDerivativeBound

/-! # The differential equation for the real defect and equivariance of epsilon -/

noncomputable section
open Classical Finset Metric Langlands.Endoscopy.SimultaneousTransfer
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean

universe w r k l p z x b y u a j t v
namespace RealKData
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W)

/-- An exponential torus chart in a component, with the transferred regular
generators and the Harish-Chandra symbols of the centre in these coordinates. -/
structure Torus (Z : Type v) (p : D.K) where
  n : ℕ
  reg : Set (EuclideanSpace ℝ (Fin n))
  isOpen : IsOpen reg
  orb : EuclideanSpace ℝ (Fin n) → (D.O p).D
  d : EuclideanSpace ℝ (Fin n) → ∀ e, D.U e
  regular : ∀ X ∈ ball 0 2 ∩ reg, orb X ∈ (D.chart p).regular
  transfer : ∀ X ∈ ball 0 2 ∩ reg, D.transfer (d X) = (D.chart p).embed (orb X)
  hc : Z → MvPolynomial (Fin n) ℂ

namespace Torus
variable {D} {Z : Type v} {p : D.K} (T : D.Torus Z p)

abbrev Space := EuclideanSpace ℝ (Fin T.n)

def domain := ball 0 2 ∩ T.reg

def value (q : D.V ⊥) (X : T.Space) : ℂ := (D.chart p).eval (T.orb X) q

def ordinary (f : C.Q) (X : T.Space) : ℂ := D.S.ordinary (D.transfer (T.d X)) f

def endoscopic (f : C.Q) (X : T.Space) : ℂ :=
  ∑ e, (D.P e).invariant (D.R e) (T.d X e) f

def difference (f : C.Q) := T.endoscopic f - T.ordinary f

/-- The two equations with the same operators at the larger Levis. Their
invariant integrals agree there by induction. Only values on the open chart
matter to the operators. -/
def Equations (act : Z → Module.End ℂ C.Q) : Prop :=
  (∀ f, ContDiffOn ℝ ∞ (T.ordinary f) T.domain) ∧
  (∀ f, ContDiffOn ℝ ∞ (T.endoscopic f) T.domain) ∧
  ∃ (I J : {i : D.L // i ≠ ⊥} → C.Q → T.Space → ℂ)
    (op : {i : D.L // i ≠ ⊥} → Z → (T.Space → ℂ) → T.Space → ℂ),
    (∀ i z g h, Set.EqOn g h T.domain → Set.EqOn (op i z g) (op i z h) T.domain) ∧
    (∀ i f, Set.EqOn (J i f) (I i f) T.domain) ∧
    (∀ z f, ∀ X ∈ T.domain, T.ordinary (act z f) X =
      constantCoefficientOperator (T.hc z) (T.ordinary f) X + ∑ i, op i z (I i f) X) ∧
    ∀ z f, ∀ X ∈ T.domain, T.endoscopic (act z f) X =
      constantCoefficientOperator (T.hc z) (T.endoscopic f) X + ∑ i, op i z (J i f) X

/-- Ordinary orbital action on the target by the restricted centre. -/
def Radial (actM : Z → Module.End ℂ (D.V ⊥)) : Prop :=
  ∀ z q, Set.EqOn (T.value (actM z q)) (constantCoefficientOperator (T.hc z) (T.value q)) T.domain

/-- The scalar equation (6) for the difference. -/
def Central (act : Z → Module.End ℂ C.Q) : Prop :=
  ∀ z f, Set.EqOn (T.difference (act z f))
    (constantCoefficientOperator (T.hc z) (T.difference f)) T.domain

end Torus
end RealKData

/-- IX.8.2 (6), and IX.8.3 (1) by detection on regular generators. -/
def RealEpsilonCenterStatement : Prop :=
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W) {Z : Type v}
    (act : Z → Module.End ℂ C.Q),
    (∀ p (T : D.Torus Z p), T.Equations act → T.Central act) ∧
    ∀ (_ : D.Locus) (actM : Z → Module.End ℂ (D.V ⊥)),
      (∀ p, ∀ δ ∈ (D.chart p).regular, ∃ T : D.Torus Z p,
        T.Equations act ∧ T.Radial actM ∧ ∃ X ∈ T.domain, T.orb X = δ) →
      D.ComponentLink → ∀ (h : D.AdmitsCorrection) z f,
        D.epsilon h (act z f) = actM z (D.epsilon h f)

end Langlands.Stabilization.Local.Archimedean
