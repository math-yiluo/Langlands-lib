import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparison
import Langlands.Stabilization.Local.Weighted.DescentCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Cancellation for a nonrelevant inducing Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Weighted MeasureTheory Classical Finset

universe u v w k r i e y x

/-- Auxiliary choices for the two transfer normalizations. Representatives above
`J` and `Z` have other projections `lift` and `tag`, respectively. Their products
index the operators on the elliptically supported cuspidal tests. -/
structure AuxiliaryTwists (Z : Type) [CommGroup Z] where
  X : Type x
  elliptic : Set X
  cusp : Submodule ℂ (X → ℂ)
  support : ∀ f : cusp, ∀ t ∉ elliptic, (f : X → ℂ) t = 0
  J : Type
  [group : CommGroup J]
  [finite : Fintype J]
  lift : J → Z
  tag : Z → J
  χ : X → J →* ℂ
  separates : ∀ t ∈ elliptic, ∃ j, χ t j ≠ 1
  act : J → Z → cusp ≃ₗ[ℂ] cusp
  multiplier : ∀ j z (f : cusp), ∀ t ∈ elliptic,
    (act j z f : X → ℂ) t = χ t (j * tag z) * (f : X → ℂ) t

attribute [instance] AuxiliaryTwists.group AuxiliaryTwists.finite

variable {Z : Type} [CommGroup Z] (A : AuxiliaryTwists.{x} Z)

def AuxiliaryTwists.dual (σ : Module.Dual ℂ A.cusp) (j : A.J) (z : Z) : Module.Dual ℂ A.cusp :=
  σ.comp (A.act j z).toLinearMap

/-- The upper sum over elliptic translates, with transfer on stable classes. -/
structure NonrelevantTests {W : Type k} [Group W] [TopologicalSpace W]
    (T : Type) [CommGroup T] {Ω : Type i} [PartialOrder Ω] [Fintype Ω]
    (R : Spectrum.{u,v,k,r,i} W Ω) where
  M : Elliptic W
  centre : T ≃* twistFixed M.L
  A : Subgroup T
  upper : Finset (T ⧸ A)
  G : (T ⧸ A) → Elliptic W
  source : Tests.{u,v}
  top : (T ⧸ A) → Ω
  ambient : ∀ s, TransferLift source (R.B (top s)) (R.SB (top s)) (R.ordinary.proj (top s))

variable {W : Type k} [Group W] [TopologicalSpace W] {T : Type} [CommGroup T]
    {Ω : Type i} [PartialOrder Ω] [Fintype Ω] {R : Spectrum.{u,v,k,r,i} W Ω}
    (P : NonrelevantTests T R) (f : P.source.Q)

namespace NonrelevantTests

def input (s : T ⧸ P.A) := R.ordinary.proj (P.top s) ((P.ambient s).lift f)

def upperValue (s : T ⧸ P.A) :=
  R.ordinary.stable (R.maps.invariant R.J) (P.top s) (P.input f s)

def induced := ∑ s ∈ P.upper, (P.G s).weight P.M * P.upperValue f s

end NonrelevantTests

/-- A complementary Levi term for one elliptic inducing constituent.
The height fibre and fixed centres may vary with the term. -/
structure EllipticBlock (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  scalar : ℂ
  aG : Submodule ℝ E
  aR : Submodule ℝ E
  aM : Submodule ℝ E
  aL : Submodule ℝ E
  complementary : DescentComplementary aG aR aM aL
  H : Type
  [comm : CommGroup H]
  D : (T ⧸ P.A) → Subgroup H
  M : Subgroup H
  L : (T ⧸ P.A) → Subgroup H
  active : Finset (T ⧸ P.A)
  subset : active ⊆ P.upper
  Z : Subgroup (T ⧸ P.A)
  [finite : Fintype Z]
  period : ∀ (z : Z) s, s ∈ active → z.val * s ∈ active
  Y : Type y
  [measurable : MeasurableSpace Y]
  μ : Measure Y
  mid : (T ⧸ P.A) → Ω
  lower : StableSystem.{u,v,i,r,k} R.B R.SB W
  restrict : ∀ s, (R.SB (P.top s)).Q →ₗ[ℂ] (R.SB (mid s)).Q
  J : Y → ∀ h, (R.B h).Test →ₗ[ℂ] ℂ

attribute [instance] EllipticBlock.comm EllipticBlock.finite EllipticBlock.measurable

namespace EllipticBlock

variable {P} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : EllipticBlock.{u,v,k,r,i,e,y} P E)

def X (s : T ⧸ P.A) : ℂ :=
  (P.G s).weight P.M * ((B.D s).relIndex (B.M ⊓ B.L s) : ℂ)⁻¹

def value (s : T ⧸ P.A) (y : B.Y) :=
  B.lower.stable (R.maps.invariant (B.J y)) (B.mid s) (B.restrict s (P.input f s))

/-- Transport to the base datum as a linear functional of the twisted
elliptic trace, with the same evaluation map for all auxiliary choices. -/
def Transport : Prop :=
  ∀ s ∈ B.active, ∃ (A : AuxiliaryTwists.{x} B.Z) (σ : Module.Dual ℂ A.cusp),
    ∀ y : B.Y, ∃ F : Module.Dual ℂ (Module.Dual ℂ A.cusp),
      ∀ j z, B.value f ((A.lift j * z).val * s) y = F (A.dual σ j z)

def Compatible : Prop :=
  (∀ (z : B.Z) s, s ∈ B.active → B.X (z.val * s) = B.X s) ∧
  (∀ s ∈ B.active, Integrable (B.value f s) B.μ) ∧ B.Transport.{u,v,k,r,i,e,y,x} f

variable [FiniteDimensional ℝ E]

def eCoeff (s : T ⧸ P.A) := descentE B.aG B.aR B.aM B.aL (B.D s) B.M (B.L s)

def term (s : T ⧸ P.A) : ℂ := if s ∈ B.active then
  B.scalar * (B.eCoeff s : ℂ) * ∫ y, B.value f s y ∂B.μ else 0

end EllipticBlock

/-- MW X.4.4(ii), pp. 1193–1195. Cancellation on elliptic traces, on each
translated family, and on the full sum after elliptic reduction and descent. -/
def NonrelevantDescentStatement : Prop :=
  (∀ {Z : Type} [CommGroup Z] [Fintype Z] (A : AuxiliaryTwists.{x} Z) (σ : Module.Dual ℂ A.cusp),
    (∀ z, ∑ j, A.dual σ j z = 0) ∧
    ∀ (F : Module.Dual ℂ (Module.Dual ℂ A.cusp)) (a : Z → ℂ),
      (∀ j z, a (A.lift j * z) = F (A.dual σ j z)) → ∑ z, a z = 0) ∧
  ∀ {W : Type k} [Group W] [TopologicalSpace W] {T : Type} [CommGroup T]
    {Ω : Type i} [PartialOrder Ω] [Fintype Ω] {R : Spectrum.{u,v,k,r,i} W Ω}
    (P : NonrelevantTests T R) (f : P.source.Q)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ B : EllipticBlock.{u,v,k,r,i,e,y} P E, B.Compatible.{u,v,k,r,i,e,y,x} f →
      (∀ s ∈ B.active, ∀ y, ∑ z : B.Z, B.value f (z.val * s) y = 0) ∧
      ∑ s ∈ P.upper, (P.G s).weight P.M * B.term f s = 0) ∧
    ∀ {ι : Type w} (q : Finset ι) (b : ι → EllipticBlock.{u,v,k,r,i,e,y} P E),
      (∀ a ∈ q, (b a).Compatible.{u,v,k,r,i,e,y,x} f) →
      (∀ s ∈ P.upper, P.upperValue f s = ∑ a ∈ q, (b a).term f s) →
      P.induced f = 0

end Langlands.Stabilization.Local.WeightedCharacters
