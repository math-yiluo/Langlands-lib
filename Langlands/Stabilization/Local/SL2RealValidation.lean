import Langlands.Stabilization.Local.SL2RealChart
import Langlands.Stabilization.Local.SL2RealSpherical
import Langlands.Stabilization.Local.Archimedean.RealEpsilon
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Real SL₂ at the split regular diagonal point with entry two -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open scoped FourierTransform SchwartzMap
namespace Langlands.Stabilization.Local.SL2Real
open Langlands.Stabilization.Local.Archimedean

def bump : ContDiffBump (17 / 4 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

def H₂ := Real.log 2

/-- The rank-one geometric term in off-diagonal coordinates. -/
def geometric : ℝ :=
  ∫ y : ℝ, bump (17 / 4 + y^2) * (Real.log (1 + (2*y/3)^2) / 2)

/-- The negative of the ordinary spectral subtraction at the chosen diagonal entry. -/
def extra : ℝ := ∫ x : ℝ, 1 / (2 * (1 + Real.exp |x|)) * height bump (H₂+x)

/-- The complex line of multiples of the chosen test, with its normalized
unweighted split orbital coordinate at the regular point. -/
abbrev source : Tests.{0,0} where
  Test := ℂ
  haar := { Line := ℂ, coord := LinearEquiv.refl ℂ ℂ }
  Index := Unit
  orbital _ := (↑(height bump H₂) : ℂ) • LinearMap.id

def row (v : ℂ) : source.Q →ₗ[ℂ] ℂ := (v / ↑(height bump H₂)) • source.eval ()

def ordinary (h : 𝓢(ℝ, ℂ)) := row (↑(raw bump) - 𝓕 (weightedTrace h) H₂)

def compactRow (J : ℝ → ℝ → ℂ) (w ν μ : ℝ) :=
  row (↑(raw bump) - compactCoefficient J w ν μ H₂)

def principalSystem : StableSystem (fun _ : Unit => source) (fun _ => source) Unit where
  proj _ := LinearMap.id
  onto _ := Function.surjective_id
  dim _ := 3
  Proper _ := Empty
  child _ := Empty.elim
  smaller _ := Empty.elim
  pair _ := Empty.elim
  rows _ := Empty.elim
  transfer _ := Empty.elim
  isTransfer _ s := s.elim

def principal (v : source.Q →ₗ[ℂ] ℂ) : source.Q →ₗ[ℂ] ℂ :=
  EndoscopicFamily.principal principalSystem (fun _ => v) ()

/-- Evaluation of compact correction minus theta defect on the spherical line. -/
def epsilonAt (I Ic : source.Q →ₗ[ℂ] ℂ) : source.Q →ₗ[ℂ] ℂ :=
  (principal Ic - Ic) - (principal (Ic - I) - (Ic - I))

universe w r k l p z x b y u a j t

/-- Matching of the two compact integrals and the two theta evaluations
at a single regular generator, for the IX.8.3 construction. -/
def Compatible (I Ic : source.Q →ₗ[ℂ] ℂ) : Prop :=
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W)
    (h : D.AdmitsCorrection) (i : D.K) (δ) (_ : δ ∈ (D.chart i).regular)
    (d : ∀ e, D.U e) (_ : D.transfer d = (D.chart i).embed δ)
    (g : C.Q) (q : source.Q),
    realComponentSum D.O (D.transfer d) g = Ic q →
    (∑ e, (D.P e).row (d e)) g = principal Ic q →
    (D.chart i).eval δ (D.c ⊥ g) = (Ic - I) q →
    (D.chart i).eval δ (D.c' ⊥ g) = principal (Ic - I) q →
    (D.chart i).eval δ (D.epsilon h g) = epsilonAt I Ic q ∧
    (D.ComponentLink → D.defect d g = principal I q - I q)

def ValidationStatement : Prop :=
  GammaOneStatement → GammaOneSeriesStatement →
  Radial bump ∧ 0 < height bump H₂ ∧ 0 < geometric ∧ 0 < extra ∧
  ∃ h : 𝓢(ℝ, ℂ), HasCompactSupport h ∧ (∀ H, h H = ↑(height bump H)) ∧
    ∀ (J : ℝ → ℝ → ℂ) (w ν μ : ℝ),
      let I := ordinary h
      let Ic := compactRow J w ν μ
      Compatible.{w,r,k,l,p,z,x,b,y,u,a,j,t} I Ic ∧
      ∀ c : ℂ, let q := source.classOf c
        I q = c * (↑geometric + ↑extra) ∧
        principal I q = c * (↑geometric + ↑extra) ∧
        Ic q = c * ↑geometric ∧
        principal Ic q = c * ↑geometric ∧
        epsilonAt I Ic q = 0 ∧ epsilonAt I Ic q = principal I q - I q

end Langlands.Stabilization.Local.SL2Real
