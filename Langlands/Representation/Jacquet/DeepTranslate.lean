import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility

/-! # Lifting central translates of Levi tests by compact averaging -/

noncomputable section
namespace Langlands.Jacquet
open MeasureTheory HarmonicAnalysis Hecke MulOpposite BaseChange Filter
universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G]
  {H : Type v} [Group H] [TopologicalSpace H]

/-- A compact level adapted to the given Levi test and central element.
In the normalized convention `δ` is the inverse half modulus. -/
structure DeepLevel (ι : H →* G) (N : Subgroup G) (δ : H →* ℂ)
    (a : Subgroup.center H) (f : SchwartzBruhat H) where
  continuous : Continuous ι
  normalizes : ι.range ≤ Subgroup.normalizer N
  smooth : IsLocallyConstant δ
  K : OpenSubgroup G
  compact : IsCompact (K : Set G)
  opposite : Subgroup G
  contracts : IsIwahoriContraction K N ι.range opposite (ι a.val)
  trivial : ∀ h : H, ι h ∈ K → δ h = 1
  invariant : f ∈ TestFunction.biInvariant (K.toSubgroup.comap ι) (K.toSubgroup.comap ι)

namespace DeepLevel
variable [T2Space G] [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [T2Space H] [NonarchimedeanGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {ι : H →* G} {N : Subgroup G} {δ : H →* ℂ}
    {a : Subgroup.center H} {f : SchwartzBruhat H} (L : DeepLevel ι N δ a f)

/-- Integrate the weighted translate on the right of the mass-one level indicator. -/
def lift (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (n : ℕ) : SchwartzBruhat G :=
  let t := TestFunction.leftTranslate (a.val ^ n) f
  let w : SchwartzBruhat H :=
    ⟨fun h => δ h * t h, L.smooth.mul t.locallyConstant, t.hasCompactSupport.mul_left⟩
  letI := Homomorphism.rightModule μ ν ι L.continuous
  HeckeAlgebra.toTestFunction μ
    (op ((HeckeAlgebra.toTestFunction ν).symm w) • HeckeAlgebra.normalizedIndicator μ L.K L.compact)

end DeepLevel

/-- Eventual equality on the actual Jacquet quotient. The endomorphism upstairs need
only descend to the indicated endomorphism downstairs. -/
def DeepTranslateStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [T2Space H] [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    {W : Type z} [AddCommGroup W] [Module ℂ W]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    {ι : H →* G} {N : Subgroup G} {δ : H →* ℂ}
    {a : Subgroup.center H} {f : SchwartzBruhat H} (L : DeepLevel ι N δ a f)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (σ : Representation ℂ H W) (hσ : IsAdmissible σ)
    (q : V →ₗ[ℂ] W) (A : Module.End ℂ V) (B : Module.End ℂ W),
    Function.Surjective q → LinearMap.ker q = relations ρ N →
    (∀ h v, σ h (q v) = δ h • q (ρ (ι h) v)) →
    (∀ v, q (A v) = B (q v)) →
    ∀ᶠ n : ℕ in atTop, twistedDistribution μ ρ hρ A (L.lift μ ν n) =
      twistedDistribution ν σ hσ B (TestFunction.leftTranslate (a.val ^ n) f)

end Langlands.Jacquet
