import Langlands.Endoscopy.EllipticSL2.NonarchimedeanTransfer
import Langlands.Endoscopy.EllipticSL2.TateLambda
import Langlands.Correspondence.RankOneArithmeticEpsilonData

/-! # Tate-normalized transfer for the elliptic torus of SL₂ over a p-adic field -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup

variable (d : F.Carrier) [Fact (¬ IsSquare d)] (ψ : NontrivialAdditiveCharacter F)

/-- The quadratic central epsilon value at the unique self-dual measure for `ψ`. -/
def padicLambda : ℂ := tateLambda F.canonicalTopologicalData d ψ (localSelfDualHaar F ψ)

theorem padicLambda_eq (dx : LocalAdditiveHaarMeasure F) (hdx : IsSelfDualMeasure F ψ dx) :
    padicLambda d ψ = tateLambda F.canonicalTopologicalData d ψ dx := by
  rw [eq_localSelfDualHaar F ψ dx hdx, padicLambda]

theorem padicLambda_sq : padicLambda d ψ ^ 2 = normWeight d (-1) :=
  (tateLambda_spec F.canonicalTopologicalData d ψ _ (isSelfDual_localSelfDualHaar F ψ)).2.1

theorem padicLambda_scale (a : F.Carrierˣ) :
    padicLambda d (ψ.scale a) = normWeight d (a : F.Carrier) * padicLambda d ψ := by
  have h := TateRecovery.scaledHaar_isSelfDual F.canonicalTopologicalData ψ _ a
    (isSelfDual_localSelfDualHaar F ψ)
  rw [padicLambda_eq d (ψ.scale a) _ h, tateLambda_scale, padicLambda]

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (t : F.Carrierˣ)

/-- Elliptic transfer, with the quadratic λ-factor determined by the additive character. -/
def padicTransfer : SchwartzBruhat (SL(2, F.Carrier)) →ₗ[ℂ] SchwartzBruhat (Torus d) :=
  nonarchimedeanTransfer d μ dt (padicLambda d ψ) t

variable {d} {u : F.Carrierˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) (f : SchwartzBruhat (SL(2, F.Carrier)))
  (g : SchwartzBruhat (Torus d))

theorem padicTransfer_inv (w : Torus d) :
    padicTransfer d ψ μ dt t f w⁻¹ = padicTransfer d ψ μ dt t f w :=
  nonarchimedeanTransfer_inv μ dt _ t f w

include hu h in
theorem transfers_iff_eq_padicTransfer :
    Transfers f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t m g ↔
      g = padicTransfer d ψ μ dt t f :=
  transfers_iff_eq_nonarchimedeanTransfer μ dt _ t hu f h g

include hu h in
theorem transfersRoot_iff_eq_padicTransfer :
    TransfersRoot f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t m
      (genuineEquiv (localStatement.1 F.Carrier d).1 g) ↔ g = padicTransfer d ψ μ dt t f :=
  (transfersRoot_iff _ _ _ _ (localStatement.1 F.Carrier d).1 m (padicLambda_sq d ψ) _).trans
    (transfers_iff_eq_padicTransfer ψ μ dt t hu h f g)

include hu h in
theorem transfersAuxiliary_iff_eq_padicTransfer (ρ χ : (Extension d)ˣ →* ℂˣ)
    (θ : Torus d →* ℂˣ) (s : F.Carrierˣ) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    let hl := (localStatement.1 F.Carrier d).1
    TransfersAuxiliary f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t ρ χ θ s m
      (auxiliaryComparison ρ hl (genuineEquiv hl g)) ↔ g = padicTransfer d ψ μ dt t f :=
  (transfersAuxiliary_iff _ _ _ _ ρ χ θ s (localStatement.1 F.Carrier d).1 m hχ hθ _).trans
    (transfersRoot_iff_eq_padicTransfer ψ μ dt t hu h f g)

theorem exists_padicTransfer [BorelSpace (Torus d)] [dt.IsHaarMeasure] :
    ∃ u : F.Carrierˣ, u ∉ normSubgroup d ∧ ∃ m : RegularMeasures d u,
      (∀ z hz, CompatibleOrbits μ dt (m z hz)) ∧
      ∀ f : SchwartzBruhat (SL(2, F.Carrier)), ∀ g : SchwartzBruhat (Torus d),
        Transfers f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t m g ↔
          g = padicTransfer d ψ μ dt t f :=
  exists_nonarchimedeanTransfer μ dt (padicLambda d ψ) t

theorem padicTransfer_scale (a : F.Carrierˣ) :
    padicTransfer d (ψ.scale a) μ dt t = normWeight d (a : F.Carrier) • padicTransfer d ψ μ dt t := by
  obtain ⟨u, hu⟩ := exists_nonNorm (localStatement.1 F.Carrier d).1
  apply LinearMap.ext
  intro φ
  rw [LinearMap.smul_apply]
  apply Subtype.ext
  refine eq_of_eqOn_regular (SchwartzBruhat.continuous _) (SchwartzBruhat.continuous _) ?_
  intro w hw
  change padicTransfer d (ψ.scale a) μ dt t φ w =
    normWeight d (a : F.Carrier) * padicTransfer d ψ μ dt t φ w
  unfold padicTransfer
  rw [nonarchimedeanTransfer_apply μ dt _ t hu φ hw,
    nonarchimedeanTransfer_apply μ dt _ t hu φ hw,
    regularTransfer_expand μ dt _ t (localStatement.1 F.Carrier d).1 hu hw,
    regularTransfer_expand μ dt _ t (localStatement.1 F.Carrier d).1 hu hw, padicLambda_scale]
  ring

/-- Changing the additive character has the same effect as rescaling the pinning. -/
theorem padicTransfer_scale_eq (a : F.Carrierˣ) :
    padicTransfer d (ψ.scale a) μ dt t = padicTransfer d ψ μ dt (a * t) := by
  obtain ⟨u, hu⟩ := exists_nonNorm (localStatement.1 F.Carrier d).1
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  refine eq_of_eqOn_regular (SchwartzBruhat.continuous _) (SchwartzBruhat.continuous _) ?_
  intro w hw
  unfold padicTransfer
  rw [nonarchimedeanTransfer_apply μ dt _ t hu φ hw,
    nonarchimedeanTransfer_apply μ dt _ (a * t) hu φ hw,
    regularTransfer_expand μ dt _ t (localStatement.1 F.Carrier d).1 hu hw,
    regularTransfer_expand μ dt _ (a * t) (localStatement.1 F.Carrier d).1 hu hw,
    padicLambda_scale, Units.val_mul, normWeight_mul (localStatement.1 F.Carrier d).1]
  ring

include hu h in
/-- The coefficient in (2.5.1), with the factor 2 in the argument of κ. -/
theorem padicTransfer_lecture {w : Torus d} (hw : w.val.val.im ≠ 0) :
    padicTransfer d ψ μ dt (Units.mk0 2 two_ne_zero) f w =
      lectureFactor (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) w *
        orbitalDifference (m w hw) f := by
  let t₂ : F.Carrierˣ := Units.mk0 2 two_ne_zero
  let hl := (localStatement.1 F.Carrier d).1
  have H := (transfers_iff_eq_padicTransfer ψ μ dt t₂ hu h f _).mpr rfl
  have H' := (transfers_iff_difference _ _ _ _ hl m hu _).mp H w hw
  rw [lectureFactor_eq _ _ hl, mul_assoc]
  exact H'

end Langlands.Endoscopy.EllipticSL2
