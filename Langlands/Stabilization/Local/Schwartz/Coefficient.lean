import Langlands.Stabilization.Local.Schwartz.FourierSeries
import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Stabilization.Local.HeightCutoff

/-! # Fourier coefficients of almost compact tests on height slices -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open Spectral HarmonicAnalysis BaseChange Endoscopy.SimultaneousTransfer

universe u v w t

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {G : Type v} [Group G] [TopologicalSpace G]

/-- The value `T((1_X ∘ H̃) φ)` of a distribution on the slice of height `X`, the Fourier
coefficient `I(π̃, X, φ)` of VIII.1.7 (1) when `T` is a twisted character. -/
def heightCoefficient [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (D : HeightChart G Λ) (T : Distribution G) (φ : D.ac)
    (X : Λ) : ℂ :=
  T (D.slice X φ)

/-- An almost compact test is Schwartz for a family of distributions when all its
height coefficients decrease rapidly. -/
def IsSchwartz [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (D : HeightChart G Λ) (𝒯 : Set (Distribution G))
    (φ : D.ac) : Prop :=
  ∀ T ∈ 𝒯, RapidlyDecreasing (heightCoefficient D T φ)

/-- The function `λ̃ ↦ I(π̃, λ̃, φ)` on the imaginary torus, defined by the Fourier series
of the height coefficients (formula (4) of VIII.1.7). -/
def spectralFunction [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (D : HeightChart G Λ) (T : Distribution G) (φ : D.ac) :
    RealTorus Λ → ℂ :=
  series (heightCoefficient D T φ)

/-- The height coefficient of an almost compact orbital class: the value of a linear form on
compact orbital classes at the class of the slice of height `X`. -/
def classCoefficient [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {D : HeightChart G Λ} {ι : Type t} (O : OrbitalChart D ι)
    (T : O.compact.Q →ₗ[ℂ] ℂ) (q : O.almost.Q) (X : Λ) : ℂ :=
  T (O.component X q)

/-- An almost compact orbital class is Schwartz for a family of linear forms on compact
orbital classes when all its height coefficients decrease rapidly. -/
def IsSchwartzClass [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {D : HeightChart G Λ} {ι : Type t} (O : OrbitalChart D ι)
    (𝒯 : Set (O.compact.Q →ₗ[ℂ] ℂ)) (q : O.almost.Q) : Prop :=
  ∀ T ∈ 𝒯, RapidlyDecreasing (classCoefficient O T q)

/-- The Fourier series of the height coefficients of an almost compact orbital class. -/
def classSpectralFunction [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {D : HeightChart G Λ} {ι : Type t} (O : OrbitalChart D ι)
    (T : O.compact.Q →ₗ[ℂ] ℂ) (q : O.almost.Q) : RealTorus Λ → ℂ :=
  series (classCoefficient O T q)

/-- The character `g ↦ exp(l(H(g)))` for a complex linear form `l` on the height space. -/
def complexCharacter (D : HeightChart G Λ) (l : V →ₗ[ℝ] ℂ) : G →* ℂˣ where
  toFun g := Units.mk0 (Complex.exp (l (D.linear (Additive.ofMul g) : V)))
    (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    simp
  map_mul' g h := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, ofMul_mul, map_add, AddSubgroup.coe_add,
      Complex.exp_add]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The twisted trace of `π̃_λ̃` with `λ̃(X₀) = 0`: twist the representation by
`exp(l ∘ H)` and the intertwiner at the chart origin by `exp(l(origin))`. -/
def complexTrace (D : HeightChart G Λ) (dg : Measure G) [dg.IsHaarMeasure]
    (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ) (A : Module.End ℂ W)
    (l : V →ₗ[ℝ] ℂ) : Distribution G :=
  twistedDistribution dg (Langlands.twist (complexCharacter D l) ρ)
    ((isAdmissible_twist_iff (complexCharacter D l) ρ
      (D.loc {x | Units.mk0 (Complex.exp (l x)) (Complex.exp_ne_zero _) = 1})).mpr hρ)
    (Complex.exp (l (D.origin : V)) • A)

/-- For a compactly supported test: finitely many nonzero slices, the twisted trace at
every complex twist as the finite exponential sum of the slice values (VIII.1.7 (2)), the
same on the imaginary torus for the imaginary twists, and the Schwartz property. -/
def CompactCoefficientStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (D : HeightChart G Λ)
    (dg : Measure G) [dg.IsHaarMeasure] {W : Type w} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ) (A : Module.End ℂ W)
    (φ : SchwartzBruhat G),
    let T := twistedDistribution dg ρ hρ A
    let c := heightCoefficient D T (D.includeTest φ)
    {X : Λ | D.slice X (D.includeTest φ) ≠ 0}.Finite ∧
    (∀ l : V →ₗ[ℝ] ℂ, complexTrace D dg ρ hρ A l φ =
      ∑ᶠ X : Λ, Complex.exp (l (X : V)) * c X) ∧
    (∀ μ : RealTorus Λ, imaginaryTrace D.linear D.loc D.origin dg ρ hρ A μ φ =
      spectralFunction D T (D.includeTest φ) μ) ∧
    ∀ 𝒯 : Set (Distribution G), IsSchwartz D 𝒯 (D.includeTest φ)

/-- The height coefficients of the class of an almost compact test are those of the test
for the pulled-back distribution. The class of a compactly supported test has only finitely
many nonzero height components and is Schwartz for every family of linear forms. -/
def ClassCoefficientStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {D : HeightChart G Λ} {ι : Type t} (O : OrbitalChart D ι),
    (∀ (T : O.compact.Q →ₗ[ℂ] ℂ) (φ : D.ac),
      classCoefficient O T (O.almost.kernel.mkQ φ) =
        heightCoefficient D (T.comp O.compact.kernel.mkQ : Distribution G) φ) ∧
    ∀ c : O.compact.Q, {X : Λ | O.component X (O.ofCompact c) ≠ 0}.Finite ∧
      ∀ 𝒯 : Set (O.compact.Q →ₗ[ℂ] ℂ), IsSchwartzClass O 𝒯 (O.ofCompact c)

/-- The compact-test relations of VIII.1.7 (1)–(2) and their form on orbital classes. -/
def CoefficientStatement : Prop :=
  CompactCoefficientStatement.{u, v, w} ∧ ClassCoefficientStatement.{u, v, t}

end Langlands.Stabilization.Local.Schwartz
