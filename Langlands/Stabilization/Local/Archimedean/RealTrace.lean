import Langlands.Stabilization.Local.Archimedean.AffineSeparation
import Langlands.Stabilization.Local.Archimedean.TraceRecursion
import Langlands.Stabilization.Local.Archimedean.RealEpsilonCenter

/-! # The symmetric trace expansion in a real torus chart, IX.8.4 -/

noncomputable section
open Classical MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open scoped ComplexConjugate ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- The image in the orbital quotient of the tests with finite-dimensional
span of the two-sided translates by the chosen compact subgroup. -/
structure CompactTranslates (C : Tests.{0,0}) where
  K : Type
  [group : Group K]
  [topology : TopologicalSpace K]
  [compact : CompactSpace K]
  act : K × K →* (C.Test →ₗ[ℂ] C.Test)

def CompactTranslates.classes {C : Tests.{0,0}} (K : CompactTranslates C) : Set C.Q :=
  {q | ∃ f : C.Test, C.classOf f = q ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => K.act k f))}

/-- Coordinates, estimates and discrete spectral data for one family of
auxiliary tests. Both Euclidean coordinate systems are centered on their
respective affine spaces. -/
structure TraceExpansion {F T : Type} (P : TraceControl T) (S : AffineSpectrum.{0,0,0,0} F) where
  B : S.Decomposition.{0,0,0,0,0,0}
  [nx : ∀ i, NormedAddCommGroup (S.X i)]
  [vx : ∀ i, NormedSpace ℝ (S.X i)]
  [borel : ∀ i, BorelSpace (S.X i)]
  [positive : ∀ i, (S.μ i).IsOpenPosMeasure]
  [ny : ∀ b, NormedAddCommGroup (B.Y b)]
  [vy : ∀ b, NormedSpace ℝ (B.Y b)]
  weight : ∀ i, ∃ N : ℕ, Integrable (fun x : S.X i => ((1 + ‖x‖) ^ N)⁻¹) (S.μ i)
  move : ∀ g i, ∃ (e : S.X i ≃ₗᵢ[ℝ] S.X (g • i)) (b : S.X (g • i)),
    ∀ x, S.move g i x = e x + b
  coord : ∀ i (b : B.plane ⁻¹' {i}), ∃ (e : S.X i ≃ₗᵢ[ℝ] B.Y b.val) (q : B.Y b.val),
    ∀ x, B.coord i b x = e x + q
  recData : ∀ b, TraceRecursion.{0,0,0,0} (B.Y b)
  top : ∀ b, (recData b).L
  scalar : B.D → ℂ
  test : ∀ b, T → (recData b).test (top b)
  bounds : ∀ b, (recData b).Bounds
  control : ∀ b, P.Controls ((recData b).P (top b)) (test b)
  approx : S.Approximation

namespace TraceExpansion
variable {F T : Type} {P : TraceControl T} {S : AffineSpectrum.{0,0,0,0} F}
  (R : TraceExpansion P S)

def discrete (a : T) : R.B.Coeff := fun b y =>
  R.scalar b * conj ((R.recData b).value (R.top b) (R.test b a) y)

def elliptic (a : T) : S.Coeff := R.B.convert (R.discrete a)

def DiscreteFormula (J : T → F → ℂ) : Prop :=
  (∀ a f b, Integrable (fun y => R.discrete a b y * R.B.χ f b y) (R.B.ν b)) ∧
  (∀ a f, HasSum (fun b => ∫ y, R.discrete a b y * R.B.χ f b y ∂R.B.ν b) (J a f))

def Solution (J : T → F → ℂ) (v : T → S.Coeff) : Prop :=
  let _ := R.nx
  let _ := R.vx
  (∀ i, P.Rapid (fun a => v a i)) ∧ (∀ a, S.Symmetric (v a)) ∧
  (∀ a, S.Represents (v a) (J a))

end TraceExpansion

universe w r k l p z x b y u a j t v
namespace RealKData.Torus
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K} (T : D.Torus Z q)

/-- In a local trivialization of the inverse-character line over the quotient. -/
abbrev Aux := {φ : T.Space → ℂ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ T.domain}

def scale (disc : T.Space → ℝ) (φ : T.Aux) : ℝ :=
  if (tsupport φ.val).Nonempty then ⨅ x : tsupport φ.val, disc x.val else 1

/-- Finite nonnegative linear combinations of suprema of directional derivatives. -/
inductive Semi : (T.Aux → ℝ) → Prop where
  | zero : Semi (fun _ => 0)
  | add (f g) : Semi f → Semi g → Semi (fun a => f a + g a)
  | mul (c : ℝ) (f) : 0 ≤ c → Semi f → Semi (fun a => c * f a)
  | deriv (n : ℕ) (m : Fin n → T.Space) : Semi
      (fun φ => ⨆ x : T.Space, ‖iteratedFDeriv ℝ n φ.val x m‖)

/-- The discriminant and seminorms defining the uniform bounds in the chart. -/
structure Chart where
  disc : T.Space → ℝ
  pos : ∀ φ, 0 < T.scale disc φ
  bounded : ∃ M : ℝ, 0 < M ∧ ∀ φ, T.scale disc φ ≤ M
  nonneg : ∀ p, T.Semi p → ∀ φ, 0 ≤ p φ
  μ : Measure T.Space
  N : Type
  [finite : Fintype N]
  [nonempty : Nonempty N]
  move : N → T.Space ≃ᵐ T.Space
  preserve : ∀ g, MeasurePreserving (move g) μ μ
  phase : N → ℂˣ
  covariance : ∀ f g x, move g x ∈ T.domain → T.ordinary f (move g x) = (phase g : ℂ)⁻¹ * T.ordinary f x

attribute [instance] Chart.finite Chart.nonempty
namespace Chart
variable {T} (H : T.Chart)

def control : TraceControl T.Aux where
  δ := T.scale H.disc
  pos := H.pos
  bounded := H.bounded
  semi := {p | T.Semi p}
  nonneg := H.nonneg
  zero := Semi.zero
  add := fun f hf g hg => Semi.add f g hf hg
  mul := fun c hc f hf => Semi.mul c f hc hf

def sym (φ : T.Aux) (x : T.Space) : ℂ :=
  (Fintype.card H.N : ℂ)⁻¹ * ∑ g : H.N, (H.phase g : ℂ)⁻¹ * φ.val (H.move g x)

def pairing (K : CompactTranslates C) (φ : T.Aux) (f : K.classes) : ℂ :=
  ∫ x, φ.val x * T.ordinary f.val x ∂H.μ

def symPairing (K : CompactTranslates C) (φ : T.Aux) (f : K.classes) : ℂ :=
  ∫ x, H.sym φ x * T.ordinary f.val x ∂H.μ

end Chart
end RealKData.Torus

/-- Symmetric elliptic expansion in one chart. The phase is the linear trace
multiplier of `AffineSpectrum`, with the convention explained there. -/
def RealTraceStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} → TraceRecursionStatement.{0,0,0,0} →
  AffineSpectrumStatement.{0,0,0,0,0,0,0} → AffineSeparationStatement.{0,0,0,0} →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
    (T : D.Torus Z q) (H : T.Chart) (K : CompactTranslates C)
    (S : AffineSpectrum.{0,0,0,0} K.classes) (R : TraceExpansion H.control S),
    (∀ φ : T.Aux, ∀ f : K.classes, Integrable (fun x => φ.val x * T.ordinary f.val x) H.μ) →
    (∀ b, ∃ eval : (R.recData b).test (R.top b) → T.Space → ℂ,
      Function.Injective eval ∧ ∀ φ x, eval (R.test b φ) x = conj (H.sym φ x)) →
    R.DiscreteFormula (H.symPairing K) →
    H.symPairing K = H.pairing K ∧ R.Solution (H.pairing K) R.elliptic ∧
    ∀ v, R.Solution (H.pairing K) v → v = R.elliptic

end Langlands.Stabilization.Local.Archimedean
