import Langlands.Endoscopy.EllipticSL2.TransferSupport
import Langlands.HarmonicAnalysis.Basic

/-! # Schwartz–Bruhat transfer from the regular semisimple set of SL₂ -/

noncomputable section

open scoped MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_compact sl2_locallyCompact

/-- Schwartz–Bruhat functions on SL₂ vanishing on the singular set. -/
def regularSource (F : Type) [NontriviallyNormedField F] :
    Submodule ℂ (SchwartzBruhat (SL(2, F))) where
  carrier := {f | ∀ δ : SL(2, F), δ.val.trace ^ 2 = 4 → f δ = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {f g} hf hg δ h := by
    change f δ + g δ = 0
    rw [hf δ h, hg δ h, add_zero]
  smul_mem' c f hf δ h := by
    change c • f δ = 0
    rw [hf δ h, smul_zero]

variable {F : Type} [NontriviallyNormedField F]

theorem regularSource_support (f : regularSource F) :
    ∀ δ ∈ tsupport (f.val : SL(2, F) → ℂ), δ.val.trace ^ 2 ≠ 4 := by
  intro δ hδ he
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hδ
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp f.val.locallyConstant δ] with y hy
  exact hy.trans (f.property δ he)

variable [ProperSpace F] {d : F} [Fact (¬ IsSquare d)] {z : Torus d}
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) [IsFiniteMeasureOnCompacts μ] (dt : Measure (Torus d))
  {v : AbsoluteValue F ℝ} (L : ℂ) (t : Fˣ) {u : Fˣ}

omit [MeasurableSpace (Torus d)] in
theorem integrable_groupOrbit (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool)
    {f : SL(2, F) → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => f (x⁻¹ * orbitRep z u i * x)) μ := by
  have hp := orbitRep_proper hz u i
  apply (hf.comp hp.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hp.isCompact_preimage hc)
  intro x hx
  exact (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

/-- Linearity of the orbital formula with zero assigned on the singular set. -/
def regularTransferLinear (v : AbsoluteValue F ℝ) (u : Fˣ) :
    SchwartzBruhat (SL(2, F)) →ₗ[ℂ] (Torus d → ℂ) where
  toFun f := regularTransfer μ dt f v L t u
  map_add' f g := by
    funext w
    change regularTransfer μ dt (fun δ => f δ + g δ) v L t u w =
      regularTransfer μ dt f v L t u w + regularTransfer μ dt g v L t u w
    by_cases hw : w.val.val.im ≠ 0
    · have he (i : Bool) : groupOrbit μ (fun δ => f δ + g δ) (orbitRep w u i) =
          groupOrbit μ f (orbitRep w u i) + groupOrbit μ g (orbitRep w u i) :=
        integral_add (integrable_groupOrbit μ hw u i f.continuous f.hasCompactSupport)
          (integrable_groupOrbit μ hw u i g.continuous g.hasCompactSupport)
      simp only [regularTransfer, ite_eq_left hw, he, add_div, mul_add, Finset.sum_add_distrib]
    · simp [regularTransfer, hw]
  map_smul' c f := by
    funext w
    change regularTransfer μ dt (fun δ => c * f δ) v L t u w =
      c * regularTransfer μ dt f v L t u w
    have he (δ : SL(2, F)) : groupOrbit μ (fun δ => c * f δ) δ = c * groupOrbit μ f δ :=
      integral_const_mul c _
    by_cases hw : w.val.val.im ≠ 0
    · simp only [regularTransfer, ite_eq_left hw, he, Fintype.sum_bool]
      ring
    · simp [regularTransfer, hw]

variable [CharZero F]

/-- Elliptic transfer on Schwartz–Bruhat functions supported in the regular semisimple set. -/
def regularSchwartzTransfer (hv : Continuous v) (hna : IsNonarchimedean v)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) :
    regularSource F →ₗ[ℂ] SchwartzBruhat (Torus d) :=
  ((regularTransferLinear μ dt L t v u).comp (regularSource F).subtype).codRestrict
    (schwartzBruhatSubmodule (Torus d)) fun f =>
      ⟨regularTransfer_locallyConstant μ dt L t hv hna hl hu f.val.locallyConstant
        f.val.hasCompactSupport (regularSource_support f), HasCompactSupport.of_compactSpace _⟩

variable (hv : Continuous v) (hna : IsNonarchimedean v) (hl : LocalClasses d)
  (hu : u ∉ normSubgroup d) (f : regularSource F) {m : RegularMeasures d u}

theorem regularSchwartzTransfer_apply (w : Torus d) :
    regularSchwartzTransfer μ dt L t hv hna hl hu f w =
      regularTransfer μ dt f.val v L t u w := rfl

theorem transfers_regularSchwartzTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) :
    Transfers f.val v L t m (regularSchwartzTransfer μ dt L t hv hna hl hu f) :=
  transfers_regularTransfer v L t h f.val.continuous f.val.hasCompactSupport

theorem transfersRoot_regularSchwartzTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hL : L ^ 2 = normWeight d (-1)) :
    TransfersRoot f.val v L t m (genuineEquiv hl (regularSchwartzTransfer μ dt L t hv hna hl hu f)) :=
  (transfersRoot_iff _ _ _ _ hl m hL _).mpr
    (transfers_regularSchwartzTransfer μ dt L t hv hna hl hu f h)

theorem transfersAuxiliary_regularSchwartzTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hL : L ^ 2 = normWeight d (-1)) (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    TransfersAuxiliary f.val v L t ρ χ θ s m (auxiliaryComparison ρ hl
      (genuineEquiv hl (regularSchwartzTransfer μ dt L t hv hna hl hu f))) :=
  (transfersAuxiliary_iff _ _ _ _ ρ χ θ s hl m hχ hθ _).mpr
    (transfersRoot_regularSchwartzTransfer μ dt L t hv hna hl hu f h hL)

theorem exists_regularSchwartzTransfer [BorelSpace (Torus d)]
    (dg : Measure (SL(2, F))) [dg.IsHaarMeasure] [dt.IsHaarMeasure] :
    ∃ m : RegularMeasures d u, (∀ z hz, CompatibleOrbits dg dt (m z hz)) ∧
      ∀ f : regularSource F, Transfers f.val v L t m (regularSchwartzTransfer dg dt L t hv hna hl hu f) ∧
        ∀ w : Torus d, regularSchwartzTransfer dg dt L t hv hna hl hu f w⁻¹ =
          regularSchwartzTransfer dg dt L t hv hna hl hu f w := by
  obtain ⟨m, h⟩ := exists_regularMeasures u dg dt
  exact ⟨m, h, fun g => ⟨transfers_regularSchwartzTransfer dg dt L t hv hna hl hu g h,
    regularTransfer_inv dg dt g.val v L t hl hu⟩⟩

end Langlands.Endoscopy.EllipticSL2
