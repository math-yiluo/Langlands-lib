import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Covering.KazhdanPatterson.KPQuadraticHaar
import Langlands.Covering.KazhdanPatterson.KPTraceLocalScalars
import Langlands.HarmonicAnalysis.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Simultaneous transfer on the split torus twisted by inversion -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion

open MeasureTheory HarmonicAnalysis KazhdanPatterson

variable (F : Type) [Field F]

/-- Coordinates on the coset of inversion in the split torus. -/
def space : TwistedSpace Fˣ Fˣ := TwistedSpace.ofAut (MulEquiv.inv Fˣ)

/-- Additive notation for the group of square classes. -/
abbrev Classes := Additive (Quadratic.Classes F)

abbrev Datum := AddChar (Classes F) ℂ

variable {F}

def cls (p : Fˣ) : Classes F := Additive.ofMul (p : Quadratic.Classes F)

def rep (a : Classes F) : Fˣ := Quadratic.rep a.toMul

/-- The toral factor with value one at the identity. -/
def factor (χ : Datum F) (p : Fˣ) : ℂ := χ (cls p)

theorem conj_eq (x p : Fˣ) : (space F).conj x p = p * (x⁻¹) ^ 2 := by
  change x⁻¹ * p * x⁻¹ = _
  rw [sq, mul_comm x⁻¹ p, mul_assoc]

variable (F) [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Both discriminant square roots have this value, including at dyadic places. -/
def root : ℂ := (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F 2) : ℂ)

variable {F} [CharZero F]

theorem finiteClasses : Finite (Classes F) := by
  let : Finite (Quadratic.Classes F) := Quadratic.finiteClasses (F := F)
  infer_instance

theorem finiteDatum : Finite (Datum F) := by
  let := finiteClasses (F := F)
  exact (AddChar.linearIndependent (Classes F) ℂ).finite

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ] (dg : Measure Fˣ) [dg.IsHaarMeasure]

theorem orbit_integrable (p : Fˣ) (f : SchwartzBruhat Fˣ) :
    Integrable (fun x => f ((space F).conj x p)) dg := by
  have := LocalFieldTopology.t2Space F
  have h : IsProperMap (fun x => (space F).conj x p) := by
    simp only [conj_eq]
    exact (Homeomorph.mulLeft p).isProperMap.comp
      ((kpTrace_isProperMap_pow (by decide : 0 < 2)).comp (Homeomorph.inv Fˣ).isProperMap)
  apply (f.continuous.comp h.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (h.isCompact_preimage f.hasCompactSupport)
  exact fun _ hx => subset_tsupport _ hx

/-- Haar on the quotient by the trivial connected centralizer, in the group chart. -/
def orbital (p : Fˣ) : SchwartzBruhat Fˣ →ₗ[ℂ] ℂ :=
  root F • ({
    toFun := fun f => ∫ x, f ((space F).conj x p) ∂dg
    map_add' := fun f g => integral_add (orbit_integrable dg p f) (orbit_integrable dg p g)
    map_smul' := fun c f => integral_smul c (fun x => f ((space F).conj x p)) } :
      SchwartzBruhat Fˣ →ₗ[ℂ] ℂ)

/-- Representatives give the full family modulo rational conjugacy. -/
def source : Tests.{0,0} where
  Test := SchwartzBruhat Fˣ
  haar := { Line := ℂ, coord := LinearEquiv.refl ℂ ℂ }
  Index := Classes F
  orbital a := orbital dg (rep a)

/-- The trivial group with mass one. Identify each test with its single value. -/
abbrev point : Tests.{0,0} where
  Test := ℂ
  haar := { Line := ℂ, coord := LinearEquiv.refl ℂ ℂ }
  Index := Unit
  orbital _ := LinearMap.id

/-- Neither torus has a proper Levi. Each datum contributes a point. -/
def diagram : Diagram.{0,0,0} where
  source := source dg
  Proper := Empty
  levi := fun i => nomatch i
  constant := fun i => nomatch i
  finiteE := finiteDatum (F := F)
  finitePlus := finiteDatum (F := F)
  E := Datum F
  Plus := Datum F
  top := Function.Embedding.refl _
  stable _ := point
  aut _ := ⊥
  Relevant _ := Empty
  pair := fun _ i => nomatch i
  restrict := fun _ i => nomatch i
  Irrelevant _ := Empty
  auxiliary := fun _ i => nomatch i
  auxRestrict := fun _ i => nomatch i

/-- The coefficient includes the second square root and the reciprocal component index. -/
def rows : (diagram dg).Rows := fun χ =>
  { regular := Set.univ
    coeff := fun _ => (@Finsupp.equivFunOnFinite (Classes F) ℂ _ (finiteClasses (F := F))).symm
      (fun a : Classes F => root F * factor χ (rep a) / 2) }

/-- Rational conjugacy, the full stabilizer, independence of representatives,
nontriviality and independent prescription of the normalized orbital integrals. -/
def OrbitStatement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μ : Measure Kˣ) [μ.IsHaarMeasure],
    (∀ p q, (space K).IsConjugate ⊤ p q ↔ cls p = cls q) ∧
    (∀ p, Nat.card ((space K).centralizer p) = 2) ∧
    (∀ p, orbital μ p = orbital μ (rep (cls p))) ∧
    Nontrivial (Classes K) ∧
    Function.Surjective (fun f : SchwartzBruhat Kˣ => fun a : Classes K => orbital μ (rep a) f)

/-- MW I.4.11(i) for the inversion torus with all its quadratic rows. -/
def TransferStatement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μ : Measure Kˣ) [μ.IsHaarMeasure],
    Nontrivial (Datum K) ∧ NonarchimedeanStatement (diagram μ) (rows μ)

end Langlands.Endoscopy.SimultaneousTransfer.Inversion