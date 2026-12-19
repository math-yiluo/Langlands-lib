import Langlands.Endoscopy.Weighted.OrbitalSupport
import Langlands.Endoscopy.Weighted.EquisingularComparison
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Mathlib.GroupTheory.DoubleCoset

/-! # A local Levi test from the double cosets meeting the unit -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v s e
variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}

abbrev Ordinary.Cells (R : Ordinary A) (M : Subgroup R.G) :=
  DoubleCoset.Quotient (M : Set R.G) (R.measure.K : Set R.G)

/-- Data for integration first over the Levi and then over its left quotient.
The test at a representative is the restriction of the conjugated unit. -/
structure LeviSlices (R : Ordinary A) (O : OrbitalSpace A p) where
  [sc : SecondCountableTopology R.G]
  M : Subgroup R.G
  groupEquiv : O.G ≃* M
  incl : O.X → R.X
  conjugation : ∀ m x, incl (m • x) = R.space.conj (groupEquiv m).val⁻¹ (incl x)
  ω : R.G →* ℂˣ
  restrict : ∀ m, ω (groupEquiv m).val = O.ω m
  unramified : ∀ k ∈ R.measure.K, ω k = 1
  [meas : MeasurableSpace (LeftQuotient M)]
  [borel : BorelSpace (LeftQuotient M)]
  [hausdorff : T2Space (LeftQuotient M)]
  dm : Measure M
  [right : dm.IsMulRightInvariant]
  haar : dm.IsHaarMeasure
  volume : dm (Subtype.val ⁻¹' (R.measure.K : Set R.G)) = 1
  ν : Measure (LeftQuotient M)
  compatible : IsCompatible M R.measure.μ dm ν
  E : Type e
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  Φ : Finset E
  a : Submodule ℝ E
  height : R.G → Finset E → a
  invariant : ∀ m : M, ∀ g k, k ∈ R.measure.K →
    twistedWeight Φ a (height (m.val * g * k)) = twistedWeight Φ a (height g)
  ratio : Y → ℂ
  test : R.G → SchwartzBruhat O.X
  unit : ∀ g x, test g x = R.coset.indicator (fun _ => 1) (R.space.conj g (incl x))

attribute [instance] LeviSlices.meas LeviSlices.borel LeviSlices.hausdorff
  LeviSlices.norm LeviSlices.inner LeviSlices.finite

namespace LeviSlices
variable {R : Ordinary A} {O : OrbitalSpace A p} (D : LeviSlices.{u,v,s,e} R O)

/-- Weighted evaluations of the restricted unit before integration over the left quotient. -/
def integrand (τ : Dist A) (g : R.G) : ℂ :=
  (D.ω g : ℂ) * twistedWeight D.Φ D.a (D.height g) * τ (O.test (D.test g))

/-- Quotient volume, character and weight, with discriminant ratio kept separate. -/
def coefficient (b : R.Cells D.M) : ℂ :=
  (D.ν.real ((fun k => (Quotient.mk _ (b.out * k) : LeftQuotient D.M)) ''
    (R.measure.K : Set R.G)) : ℂ) * (D.ω b.out : ℂ) * twistedWeight D.Φ D.a (D.height b.out)

/-- A cell in which the class fiber can contribute to the hyperspecial unit. -/
def meets (c : Y) (b : R.Cells D.M) : Prop :=
  ∃ x, O.π x = c ∧ R.space.conj b.out (D.incl x) ∈ R.coset

/-- The orbital integration formula on generators of the fiber. -/
def generators (c : Y) : Set (Dist A) :=
  {τ | τ ∈ geometricAt A (classFilter p c) ∧
    Integrable (fun z : LeftQuotient D.M => D.integrand τ z.out) D.ν ∧
    R.r τ = D.ratio c * ∫ z : LeftQuotient D.M, D.integrand τ z.out ∂D.ν}

/-- Local compactness modulo the Levi of conjugators into the unit, constancy
of the relative discriminant factor, and generation by the sliced integrals. -/
def AtClass (c : Y) : Prop :=
  ∃ L : Set R.G, IsCompact L ∧ ∀ᶠ y in 𝓝 c,
    (∀ g x, O.π x = y → R.space.conj g (D.incl x) ∈ R.coset → ∃ m : D.M, m.val * g ∈ L) ∧
    D.ratio y = D.ratio c ∧ geometricAt A (classFilter p y) ≤ Submodule.span ℂ (D.generators y)

end LeviSlices

/-- The character cancels the equivariance of the orbital quotient. -/
def SliceInvarianceStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] (p : A.Index → Y)
    (R : Ordinary A) (O : OrbitalSpace A p) (D : LeviSlices.{u,v,s,e} R O)
    (τ : Dist A) (m : D.M) (g k : R.G), k ∈ R.measure.K →
    D.integrand τ (m.val * g * k) = D.integrand τ g

/-- A finite sum of actual Levi tests represents the form on every nearby fiber. -/
def EquisingularTestStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (R : Ordinary A) (O : OrbitalSpace A p) (D : LeviSlices.{u,v,s,e} R O)
    (c : Y), D.AtClass c → ∃ P : Finset (R.Cells D.M), ∀ᶠ y in 𝓝 c,
      (∀ b, D.meets y b → b ∈ P) ∧ ∀ τ ∈ geometricAt A (classFilter p y),
        R.r τ = τ (D.ratio c • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out))

/-- At the regular indices approaching this class only the diagonal germ remains. -/
def EquisingularDiagonalStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (R : Ordinary A) (O : OrbitalSpace A p) (D : LeviSlices.{u,v,s,e} R O)
    (c : Y), D.AtClass c → ∀ g, IsGerm A (classFilter p c) g →
      (∀ᶠ i in classFilter p c, R.r (A.eval i) = R.r (g (A.eval i))) ∧
      ∃ H : LeviGerms A, H.diagonal = g ∧ H.Expands R (classFilter p c) ∧
        H.Vanishes (classFilter p c)

def EquisingularSlicesStatement : Prop :=
  SliceInvarianceStatement.{u,v,s,e} ∧ EquisingularTestStatement.{u,v,s,e} ∧
    EquisingularDiagonalStatement.{u,v,s,e}

end Langlands.Endoscopy.Weighted.Unramified
