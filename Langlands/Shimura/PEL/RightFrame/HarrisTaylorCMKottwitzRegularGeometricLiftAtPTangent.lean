import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricNormalization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularOrdinaryTangentTransport

/-! # Tangent normalization of the geometric orbital factor at \(p\) -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance] localPointsMeasurableSpace localPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n} {a : RegularRationalStableClass D}
  {ζ : D.rationalInvolution.similitudes}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local notation "σ" => D.rationalInvolution
local notation "Fp" => BaseField p
local notation "Gp" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "diag" x:max => ((σ).diagonalPoints Fp x : Gp)
local notation "proj" x:max => (localSplit p σ ((σ).finiteAdelicDiagonal x)).1
local notation "Cp" x:max => twistedCentralizer (MonoidHom.id Gp) x
local notation "incl" x:max => (σ).similitudeCentralizerPointsContinuousEquiv x Fp

/-- The \(p\)-factor of the geometric centralizer Haar of a rational lift
is associated with the common reference tangent volume. -/
abbrev RegularGeometricLiftAtPTangentStatement
    (M : RegularStableCentralizerMeasures D a p)
    (R : ReferenceCentralizerHaar (diag M.reference)) : Prop :=
  have := ‹IsScalarTower E K A›;
  D.IsDivision → IsRegularRational D M.reference →
    (σ).IsGeometricallyConjugate M.reference ζ →
    R.measure = M.finite.atP.map (incl M.reference) →
    ∀ e : RegularCentralizerTransport D M.reference ζ,
      R.volume.AssociatedOrdinaryHaar (proj ζ)
        (M.finite.atP.map ((e.pointsContinuousEquiv Fp).trans (centralizerAtPContinuousEquiv p ζ)))

set_option maxHeartbeats 1000000 in
theorem regularGeometricLiftAtPTangent (C : GeometricChart c θ)
    (M : RegularStableCentralizerMeasures D a p)
    (R : ReferenceCentralizerHaar (diag M.reference)) :
    RegularGeometricLiftAtPTangentStatement (ζ := ζ) M R := by
  intro hD hγ hζ hR e
  have h := regularOrdinaryTangentTransport (e := e) C R hD hγ hζ
  let eₚ := e.pointsContinuousEquiv Fp
  have hm : R.measure.map (e.ordinaryAtPEquiv (p := p)) =
      M.finite.atP.map (eₚ.trans (incl ζ)) := by
    have h₁ : Measurable (incl M.reference : _ → _) := (incl M.reference).continuous.measurable
    have h₂ : Measurable (e.ordinaryAtPEquiv (p := p) : _ → _) :=
      (e.ordinaryAtPEquiv (p := p)).continuous.measurable
    rw [hR, Measure.map_map h₂ h₁]
    congr 1
    funext z
    change (incl ζ) (eₚ ((incl M.reference).symm ((incl M.reference) z))) =
      (incl ζ) (eₚ z)
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [hm] at h
  have transfer (x : Gp) (hx : x = diag ζ)
      (b : ((σ).similitudeCentralizerInvolution ζ).Points Fp ≃ₜ* Cp x)
      (hb : ∀ t, (b t).val = ((incl ζ) t).val) :
      R.volume.AssociatedOrdinaryHaar x (M.finite.atP.map (eₚ.trans b)) := by
    subst x
    have he : b = incl ζ := ContinuousMulEquiv.ext fun t => Subtype.ext (hb t)
    rw [he]
    exact h
  exact transfer (proj ζ) (by rw [localSplit_apply_fst, finiteLocalMap_diagonal])
    (centralizerAtPContinuousEquiv p ζ) (fun _ => rfl)

end Langlands.Shimura.KottwitzGlobal
