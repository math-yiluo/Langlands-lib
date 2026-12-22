import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparison
import Langlands.Stabilization.Local.WeightedCharacters.DescentFibre
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Descent of endoscopic weighted characters from a relevant Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Coefficient Weighted MeasureTheory Classical Finset

universe u v w k r i e y

/-- Fixed inducing datum `R`, its Levi extension `M`, and the elliptic supports.
Only the complementary Levi spaces are indexed by `Λ`. -/
structure RelevantCentres (W : Type k) [Group W] [TopologicalSpace W]
    (Z : Type) [CommGroup Z] (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Λ : Type w) where
  R : Elliptic W
  M : Elliptic W
  fixed : Z ≃* fixedH R.D
  T : Subgroup Z
  connected : T.map fixed.toMonoidHom = (neutral (fixedH R.D)).subgroupOf (fixedH R.D)
  A : Subgroup T
  B : Subgroup T
  C : Λ → Subgroup T
  ker : ∀ l, A ≤ (descentProjection B (C l)).ker
  spans : ∀ l, B ⊔ C l = ⊤
  finite : ∀ l, A.relIndex (B ⊓ C l) ≠ 0
  aG : Submodule ℝ E
  aR : Submodule ℝ E
  aM : Submodule ℝ E
  aL : Λ → Submodule ℝ E
  complementary : ∀ l, DescentComplementary aG aR aM (aL l)
  upper : Finset (T ⧸ A)
  lower : ∀ l, Finset (T ⧸ C l)
  G : (T ⧸ A) → Elliptic W
  L : ∀ l, (T ⧸ C l) → Elliptic W
  D : (T ⧸ A) → Subgroup Z
  F : Subgroup Z
  H : ∀ l, (T ⧸ C l) → Subgroup Z

variable {W : Type k} [Group W] [TopologicalSpace W] {Z : Type} [CommGroup Z]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type w} [Fintype Λ] (P : RelevantCentres W Z E Λ)

namespace RelevantCentres

def project (l : Λ) := weightClass (descentProjection P.B (P.C l)) (P.ker l)

/-- Keep the base translate over `M` and the elliptic translates over `l`. -/
def occurs (l : Λ) (s : P.T ⧸ P.A) : Prop :=
  (P.project l s).1 = 1 ∧ (P.project l s).2 ∈ P.lower l

/-- The fixed-centre coefficient identities of X.4.1 at the three levels,
and the geometric support and containment conditions of II.1.14. -/
def Compatible : Prop :=
  P.B ≤ P.F.subgroupOf P.T ∧
  P.M.weight P.R = (P.B.relIndex (P.F.subgroupOf P.T) : ℂ)⁻¹ ∧
  (∀ s ∈ P.upper, (P.G s).weight P.R = (P.A.relIndex ((P.D s).subgroupOf P.T) : ℂ)⁻¹ ∧
    P.A ≤ (P.D s).subgroupOf P.T ∧ P.D s ⊔ P.T = ⊤) ∧
  (∀ l, ∀ t ∈ P.lower l, (P.L l t).weight P.R =
    ((P.C l).relIndex ((P.H l t).subgroupOf P.T) : ℂ)⁻¹ ∧ P.C l ≤ (P.H l t).subgroupOf P.T) ∧
  ∀ l s, P.occurs l s → s ∈ P.upper ∧ P.D s ≤ P.F ⊓ P.H l (P.project l s).2

def d (l : Λ) := descentD P.aG P.aR P.aM (P.aL l)

def eCoeff (l : Λ) (s : P.T ⧸ P.A) :=
  descentE P.aG P.aR P.aM (P.aL l) (P.D s) P.F (P.H l (P.project l s).2)

end RelevantCentres

variable {Ω : Type i} [PartialOrder Ω] [Fintype Ω] (R : Spectrum.{u,v,k,r,i} W Ω)

/-- Transfer representatives at both levels and the two routes for the
constant term. The second inducing datum uses its own stable subtraction. -/
structure RelevantTests where
  source : Tests.{u,v}
  levi : Λ → Tests.{u,v}
  top : (P.T ⧸ P.A) → Ω
  mid : ∀ l, (P.T ⧸ P.C l) → Ω
  lower : StableSystem.{u,v,i,r,k} R.B R.SB W
  constant : ∀ l, source.Q →ₗ[ℂ] (levi l).Q
  ambient : ∀ s, TransferLift source (R.B (top s)) (R.SB (top s)) (R.ordinary.proj (top s))
  transfer : ∀ l t, TransferLift (levi l) (R.B (mid l t)) (R.SB (mid l t)) (lower.proj (mid l t))
  restrict : ∀ l s, (R.SB (top s)).Q →ₗ[ℂ] (R.SB (mid l (P.project l s).2)).Q

namespace RelevantTests
variable {P R} (C : RelevantTests P R) {Y : Type y} [MeasurableSpace Y]
    (μ : Measure Y) (J : Y → ∀ h, (R.B h).Test →ₗ[ℂ] ℂ) (f : C.source.Q)

def upperInput (s : P.T ⧸ P.A) := R.ordinary.proj (C.top s) ((C.ambient s).lift f)

def lowerInput (l : Λ) (t : P.T ⧸ P.C l) :=
  C.lower.proj (C.mid l t) ((C.transfer l t).lift (C.constant l f))

def upperValue (s : P.T ⧸ P.A) :=
  R.ordinary.stable (R.maps.invariant R.J) (C.top s) (C.upperInput f s)

def lowerValue (l : Λ) (t : P.T ⧸ P.C l) (y : Y) :=
  C.lower.stable (R.maps.invariant (J y)) (C.mid l t) (C.lowerInput f l t)

def induced := ∑ s ∈ P.upper, (P.G s).weight P.M * C.upperValue f s

def inducing (l : Λ) (y : Y) :=
  ∑ t ∈ P.lower l, (P.L l t).weight P.R * C.lowerValue J f l t y

/-- Stable descent with the actual stable factors, on transferred tests.
The integral is over the height fibre, with counting measure in the lattice case. -/
def StableDescent : Prop :=
  ∀ s ∈ P.upper, C.upperValue f s = ∑ l, if P.occurs l s then
    let t := (P.project l s).2
    (P.eCoeff l s : ℂ) * ∫ y, C.lower.stable (R.maps.invariant (J y)) (C.mid l t)
      (C.restrict l s (C.upperInput f s)) ∂μ else 0

end RelevantTests

/-- MW X.4.4, proposition (i), pp. 1193–1194. Fix the inducing translate,
regroup its elliptic extensions and descend the endoscopic character. -/
def RelevantDescentStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W] {Z : Type} [CommGroup Z]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type w} [Fintype Λ] (P : RelevantCentres W Z E Λ), P.Compatible →
    (∀ l, ∀ t ∈ P.lower l, ∃ s ∈ P.upper, P.project l s = (1, t)) ∧
    (∀ l (a : (P.T ⧸ P.C l) → ℂ),
      (∑ s ∈ P.upper, (P.G s).weight P.M *
        (if P.occurs l s then (P.eCoeff l s : ℂ) * a (P.project l s).2 else 0)) =
        (P.d l : ℂ) * ∑ t ∈ P.lower l, (P.L l t).weight P.R * a t) ∧
    ∀ {Ω : Type i} [PartialOrder Ω] [Fintype Ω] (R : Spectrum.{u,v,k,r,i} W Ω)
      (C : RelevantTests P R) {Y : Type y} [MeasurableSpace Y] (μ : Measure Y)
      (J : Y → ∀ h, (R.B h).Test →ₗ[ℂ] ℂ) (f : C.source.Q),
      C.StableDescent μ J f →
      (∀ l s, P.occurs l s → C.restrict l s (C.upperInput f s) = C.lowerInput f l (P.project l s).2) →
      (∀ l, ∀ t ∈ P.lower l, Integrable (C.lowerValue J f l t) μ) →
      (∀ l, Integrable (C.inducing J f l) μ) ∧
      C.induced f = ∑ l, (P.d l : ℂ) * ∫ y, C.inducing J f l y ∂μ

end Langlands.Stabilization.Local.WeightedCharacters
