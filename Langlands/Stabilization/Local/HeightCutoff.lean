import Langlands.Stabilization.Local.SpectralMeasure
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Height cutoffs and imaginary twists of the twisted trace -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Spectral
open BaseChange HarmonicAnalysis

universe u v w

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {G : Type v} [Group G] [TopologicalSpace G] (H : Additive G →+ Λ)
    (hH : IsLocallyConstant fun g => H (Additive.ofMul g))

/-- Multiply by a function of the height, allowing a translated origin. -/
def heightMultiply (hH : IsLocallyConstant fun g => H (Additive.ofMul g))
    (o : Λ) (b : Λ → ℂ) : Module.End ℂ (SchwartzBruhat G) :=
  Distribution.multiplyTest ⟨_, hH.comp fun x => b (o + x)⟩

/-- Imaginary character of the acting group, with the residue normalization
included in the height. -/
def heightCharacter (μ : RealTorus Λ) : G →* ℂˣ where
  toFun g := Units.mk0 (phase (H (Additive.ofMul g)) μ) (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    change phase (H 0) μ = 1
    simp [phase]
  map_mul' g h := by
    apply Units.ext
    change phase (H (Additive.ofMul g + Additive.ofMul h)) μ =
      phase (H (Additive.ofMul g)) μ * phase (H (Additive.ofMul h)) μ
    simp only [map_add, phase, AddSubgroup.coe_add, Complex.ofReal_add, add_mul, Complex.exp_add]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Twist the representation and the value of the intertwiner at the chart origin. -/
def imaginaryTrace (hH : IsLocallyConstant fun g => H (Additive.ofMul g))
    (o : Λ) (dg : Measure G) [dg.IsHaarMeasure] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (A : Module.End ℂ V) (μ : RealTorus Λ) : Distribution G :=
  twistedDistribution dg (Langlands.twist (heightCharacter H μ) ρ)
    ((isAdmissible_twist_iff (heightCharacter H μ) ρ
      (hH {x | Units.mk0 (phase x μ) (Complex.exp_ne_zero _) = 1})).mpr hρ) (phase o μ • A)

/-- Fourier recovery and the criterion for trace support at a single height
used in VIII.1.4(5). -/
def HeightCutoffStatement : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    FullLattice Λ →
    ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
      [TotallyDisconnectedSpace G] (H : Additive G →+ Λ)
      (hH : IsLocallyConstant fun g => H (Additive.ofMul g)) (o : Λ)
      (dg : Measure G) [dg.IsHaarMeasure] {V : Type w} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
      (f : SchwartzBruhat G),
    let D := twistedDistribution dg ρ hρ A
    let T := fun μ => imaginaryTrace H hH o dg ρ hρ A μ f
    (∀ y : Λ, (∫ μ, phase (-y) μ * T μ ∂σ) =
      D (heightMultiply H hH o (fun x => if x = y then 1 else 0) f)) ∧
    ∀ y : Λ, (∀ μ, T μ = phase y μ * D f) ↔
      (∀ b : Λ → ℂ, D (heightMultiply H hH o b f) = b y * D f)

end Langlands.Stabilization.Local.Spectral
