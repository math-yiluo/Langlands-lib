import Langlands.Global.SimilitudeFiniteTraceCompatibility
import Langlands.Global.SimilitudeSliceEquiv
import Langlands.Shimura.Unitary.SimilitudeCentralizerTwist
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Finite adelic transport of conjugate Harris centralizers -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.BaseChange Langlands.CentralSimple Langlands.Global Langlands.TraceFormula
open Langlands.QuotientIntegration Langlands.Shimura.KottwitzReal
open Langlands.Shimura.AlgebraInvolution

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Ordinary conjugation on the centralizers of two named conjugate points. -/
def centralizerConjOfEq (x g h : G) (hx : twistedConj (MonoidHom.id G) x g = h) :
    twistedCentralizer (MonoidHom.id G) g ≃ₜ* twistedCentralizer (MonoidHom.id G) h :=
  (twistedCentralizerConj (MonoidHom.id G) x g).trans
    (subgroupContinuousMulEquivOfEq (congrArg (twistedCentralizer (MonoidHom.id G)) hx))

@[simp]
theorem centralizerConjOfEq_val (x g h : G) (hx : twistedConj (MonoidHom.id G) x g = h)
    (z : twistedCentralizer (MonoidHom.id G) g) :
    (centralizerConjOfEq x g h hx z).val = x⁻¹ * z.val * x := rfl

/-- Left translation on orbit parameters, expressed with the named conjugate point. -/
def centralizerQuotientConjOfEq (x g h : G) (hx : twistedConj (MonoidHom.id G) x g = h) :
    LeftQuotient (twistedCentralizer (MonoidHom.id G) g) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id G) h) :=
  (twistedQuotientConj (MonoidHom.id G) x g).trans
    (leftQuotientEquivOfEq (congrArg (twistedCentralizer (MonoidHom.id G)) hx))

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

theorem orbitalIntegral_centralizerQuotientConjOfEq (x g h : G)
    (hx : twistedConj (MonoidHom.id G) x g = h)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) g))) (φ : G → ℂ) :
    orbitalIntegral h (ν.map (centralizerQuotientConjOfEq x g h hx)) φ = orbitalIntegral g ν φ := by
  subst h
  have hq : (centralizerQuotientConjOfEq x g _ rfl : _ → _) =
      twistedQuotientConj (MonoidHom.id G) x g := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  rw [hq]
  exact twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id G) x g ν φ

variable [MeasurableSpace G] [BorelSpace G]

theorem isCompatible_centralizerQuotientConjOfEq (x g h : G)
    (hx : twistedConj (MonoidHom.id G) x g = h)
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (μg : Measure (twistedCentralizer (MonoidHom.id G) g)) [μg.IsMulRightInvariant]
    (νg : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) g)))
    (hg : IsCompatible (twistedCentralizer (MonoidHom.id G) g) μ μg νg) :
    letI := isMulRightInvariant_map (centralizerConjOfEq x g h hx) μg
    IsCompatible (twistedCentralizer (MonoidHom.id G) h) μ (μg.map (centralizerConjOfEq x g h hx))
      (νg.map (centralizerQuotientConjOfEq x g h hx)) := by
  subst h
  have hq : (centralizerQuotientConjOfEq x g _ rfl : _ → _) =
      twistedQuotientConj (MonoidHom.id G) x g := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  rw [hq]
  exact isCompatible_twistedQuotientConj_borel (MonoidHom.id G) x g μg μ νg hg

end Conjugation

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) (γ η : σ.similitudes)

local notation "B" => σ.similitudeCentralizerAlgebra γ
local notation "B'" => σ.similitudeCentralizerAlgebra η
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "τ'" => σ.similitudeCentralizerInvolution η
local notation "Af" => FiniteAdeles ℚ
local notation "A'f" => Af ⊗[ℚ] A
local notation "Gf" => σ.FiniteAdelicPoints
local notation "s" => σ.baseChange Af
local notation "g" => σ.underlyingUnit γ
local notation "g'" => σ.underlyingUnit η
local notation "gf" => σ.finiteAdelicDiagonal γ
local notation "gf'" => σ.finiteAdelicDiagonal η

private local instance : Module.Flat ℚ Af := by
  let : Module.Free ℚ Af := Module.Free.of_divisionRing ℚ Af
  exact Module.Flat.of_free

omit [Module.Finite ℚ A] in
theorem underlyingUnit_conj (x : Gf) (hx : twistedConj (MonoidHom.id Gf) x gf = gf') :
    extendUnit (F := ℚ) Af g' = (s).underlyingUnit (x⁻¹ : Gf) * extendUnit (F := ℚ) Af g *
      ((s).underlyingUnit (x⁻¹ : Gf))⁻¹ := by
  let f : Gf →* A'fˣ := (s).underlyingUnit
  have h : f gf' = f (x⁻¹ * gf * x) := congrArg f hx.symm
  change f gf' = f (x⁻¹) * f gf * (f (x⁻¹))⁻¹
  rw [h, _root_.map_mul f, _root_.map_mul f, ← _root_.map_inv f, inv_inv]

local notation "Cf" δ:max => twistedCentralizer (MonoidHom.id Gf) (σ.finiteAdelicDiagonal δ)

set_option maxHeartbeats 1300000 in
/-- The finite intertwiner uses the same ordinary conjugation on point
groups as transport of the finite orbital measure. -/
theorem finiteCentralizerConj_twist_diagram (x : Gf)
    (hx : twistedConj (MonoidHom.id Gf) x gf = gf')
    (τm : AlgebraInvolution ℚ B)
    (p : (Af ⊗[ℚ] B) ≃ₐ[Af] (Af ⊗[ℚ] B'))
    (hp : ∀ w, p (τm.baseChange Af w) = (τ').baseChange Af (p w))
    (e : (Af ⊗[ℚ] B) ≃ₐ[Af] (Af ⊗[ℚ] B))
    (he : ∀ w, e (τm.baseChange Af w) = (τ).baseChange Af (e w))
    (hpull : ∀ v : Af ⊗[ℚ] B,
      σ.similitudeCentralizerInclusion η Af (p (e.symm v)) =
        unitConjugationAlgEquiv (F := Af) ((s).underlyingUnit (x⁻¹ : Gf))
          (σ.similitudeCentralizerInclusion γ Af v))
    (z : (τ).FiniteAdelicPoints) :
    let c₁ : (τ).FiniteAdelicPoints ≃ₜ* Cf γ := σ.similitudeCentralizerPointsContinuousEquiv γ Af
    let c₂ : (τ').FiniteAdelicPoints ≃ₜ* Cf η := σ.similitudeCentralizerPointsContinuousEquiv η Af
    let c₃ := similitudePointsContinuousEquiv τm (τ') Af p hp
    let c₄ := finiteAdelicSimilitudesEquiv (τ) τm e he
    c₂ (c₃ (c₄.symm z)) = centralizerConjOfEq x gf gf' hx (c₁ z) := by
  dsimp only
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext (hpull (((τ).baseChange Af).underlyingUnit z))
  · change Points.multiplier σ Af
      ((σ.similitudeCentralizerPointsContinuousEquiv η Af)
        ((similitudePointsContinuousEquiv τm (τ') Af p hp)
          ((finiteAdelicSimilitudesEquiv (τ) τm e he).symm z))).val =
      Points.multiplier σ Af (x⁻¹ * (σ.similitudeCentralizerPointsContinuousEquiv γ Af z).val * x)
    rw [show (σ.similitudeCentralizerPointsContinuousEquiv η Af :
      (τ').FiniteAdelicPoints → Cf η) = σ.similitudeCentralizerPointsEquiv η Af from rfl,
      similitudeCentralizerPointsEquiv_multiplier, similitudePointsContinuousEquiv_multiplier]
    have hm : Points.multiplier τm Af ((finiteAdelicSimilitudesEquiv (τ) τm e he).symm z) =
        Points.multiplier (τ) Af z := by
      exact Units.ext rfl
    rw [hm, _root_.map_mul, _root_.map_mul, _root_.map_inv]
    rw [show (σ.similitudeCentralizerPointsContinuousEquiv γ Af :
      (τ).FiniteAdelicPoints → Cf γ) = σ.similitudeCentralizerPointsEquiv γ Af from rfl,
      similitudeCentralizerPointsEquiv_multiplier]
    let a := Points.multiplier σ Af x
    let b := Points.multiplier (τ) Af z
    change b = a⁻¹ * b * a
    rw [mul_comm a⁻¹ b, mul_assoc, inv_mul_cancel, mul_one]

end Langlands.Shimura.KottwitzGlobal
