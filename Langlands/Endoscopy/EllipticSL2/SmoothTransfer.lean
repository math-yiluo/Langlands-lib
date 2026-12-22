import Langlands.Endoscopy.EllipticSL2.TransferGerm
import Langlands.Endoscopy.EllipticSL2.TorusExtension

/-! # Smooth elliptic transfer for every Schwartz–Bruhat test on SL₂ -/

noncomputable section

open scoped MatrixGroups Topology NNReal
open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ) {v : AbsoluteValue F ℝ} {u u' : Fˣ}
  (hv : Continuous v) (hna : IsNonarchimedean v)
  (hmod : ∀ a : Fˣ, ((distribHaarChar F a : ℝ≥0) : ℝ) = v a)
  (hl : LocalClasses d) (hu : u ∉ normSubgroup d)

include hv hna hmod hl hu in
theorem existsUnique_smoothTransfer (f : SchwartzBruhat (SL(2, F))) :
    ∃! g : SchwartzBruhat (Torus d), ∀ w : Torus d, w.val.val.im ≠ 0 →
      g w = regularTransferLinear μ dt L t v u f w :=
  existsUnique_torus_extension _ (regularTransfer_germ μ dt L t hv hna hmod hl hu f)

/-- Linear transfer on all Schwartz–Bruhat functions, determined by the regular orbital formula. -/
def smoothTransfer : SchwartzBruhat (SL(2, F)) →ₗ[ℂ] SchwartzBruhat (Torus d) :=
  let A := regularTransferLinear μ dt L t v u
  let e := existsUnique_smoothTransfer μ dt L t hv hna hmod hl hu
  let B := fun f => (e f).choose
  have h (f : SchwartzBruhat (SL(2, F))) (w : Torus d) (hw : w.val.val.im ≠ 0) :
      B f w = A f w := (e f).choose_spec.1 w hw
  { toFun := B
    map_add' := by
      intro f g
      refine ((e (f + g)).choose_spec.2 _ ?_).symm
      intro w hw
      change B f w + B g w = A (f + g) w
      rw [map_add, Pi.add_apply, h f w hw, h g w hw]
    map_smul' := by
      intro c f
      refine ((e (c • f)).choose_spec.2 _ ?_).symm
      intro w hw
      change c • B f w = A (c • f) w
      rw [map_smul, Pi.smul_apply, h f w hw] }

variable (f : SchwartzBruhat (SL(2, F))) {m : RegularMeasures d u}

theorem smoothTransfer_apply {w : Torus d} (hw : w.val.val.im ≠ 0) :
    smoothTransfer μ dt L t hv hna hmod hl hu f w = regularTransfer μ dt f v L t u w :=
  (existsUnique_smoothTransfer μ dt L t hv hna hmod hl hu f).choose_spec.1 w hw

theorem smoothTransfer_regularSource (g : regularSource F) :
    smoothTransfer μ dt L t hv hna hmod hl hu g.val = regularSchwartzTransfer μ dt L t hv hna hl hu g :=
  ((existsUnique_smoothTransfer μ dt L t hv hna hmod hl hu g.val).choose_spec.2 _
    (fun _ _ => rfl)).symm

theorem smoothTransfer_independent (hu' : u' ∉ normSubgroup d) :
    smoothTransfer μ dt L t hv hna hmod hl hu = smoothTransfer μ dt L t hv hna hmod hl hu' := by
  apply LinearMap.ext
  intro g
  refine ((existsUnique_smoothTransfer μ dt L t hv hna hmod hl hu g).choose_spec.2 _ ?_).symm
  intro w hw
  exact (smoothTransfer_apply μ dt L t hv hna hmod hl hu' g hw).trans
    (regularTransfer_congr μ dt g v L t hl hu' hu (Or.inl rfl))

theorem smoothTransfer_inv (z : Torus d) :
    smoothTransfer μ dt L t hv hna hmod hl hu f z⁻¹ =
      smoothTransfer μ dt L t hv hna hmod hl hu f z := by
  have hc := (smoothTransfer μ dt L t hv hna hmod hl hu f).continuous
  refine congrFun (eq_of_eqOn_regular (hc.comp continuous_inv) hc ?_) z
  intro w hw
  have hwi : (w⁻¹).val.val.im ≠ 0 := by rw [torus_inv_val]; simpa using hw
  rw [Function.comp_apply, smoothTransfer_apply μ dt L t hv hna hmod hl hu f hwi,
    smoothTransfer_apply μ dt L t hv hna hmod hl hu f hw, regularTransfer_inv μ dt f v L t hl hu]

theorem transfers_iff_eq_smoothTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (g : SchwartzBruhat (Torus d)) :
    Transfers f v L t m g ↔ g = smoothTransfer μ dt L t hv hna hmod hl hu f := by
  rw [transfers_iff_regularTransfer v L t hl hu hu h f.continuous f.hasCompactSupport]
  constructor
  · exact (existsUnique_smoothTransfer μ dt L t hv hna hmod hl hu f).choose_spec.2 g
  · rintro rfl w hw
    exact smoothTransfer_apply μ dt L t hv hna hmod hl hu f hw

theorem transfers_smoothTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) :
    Transfers f v L t m (smoothTransfer μ dt L t hv hna hmod hl hu f) :=
  (transfers_iff_eq_smoothTransfer μ dt L t hv hna hmod hl hu f h _).mpr rfl

theorem transfersRoot_smoothTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hL : L ^ 2 = normWeight d (-1)) :
    TransfersRoot f v L t m (genuineEquiv hl (smoothTransfer μ dt L t hv hna hmod hl hu f)) :=
  (transfersRoot_iff _ _ _ _ hl m hL _).mpr
    (transfers_smoothTransfer μ dt L t hv hna hmod hl hu f h)

theorem transfersAuxiliary_smoothTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hL : L ^ 2 = normWeight d (-1)) (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    TransfersAuxiliary f v L t ρ χ θ s m (auxiliaryComparison ρ hl
      (genuineEquiv hl (smoothTransfer μ dt L t hv hna hmod hl hu f))) :=
  (transfersAuxiliary_iff _ _ _ _ ρ χ θ s hl m hχ hθ _).mpr
    (transfersRoot_smoothTransfer μ dt L t hv hna hmod hl hu f h hL)

theorem exists_smoothTransfer [BorelSpace (Torus d)] [dt.IsHaarMeasure] :
    ∃ m : RegularMeasures d u, (∀ z hz, CompatibleOrbits μ dt (m z hz)) ∧
      ∀ f : SchwartzBruhat (SL(2, F)), ∀ g : SchwartzBruhat (Torus d),
        Transfers f v L t m g ↔ g = smoothTransfer μ dt L t hv hna hmod hl hu f := by
  obtain ⟨m, h⟩ := exists_regularMeasures u μ dt
  exact ⟨m,h,fun f => transfers_iff_eq_smoothTransfer μ dt L t hv hna hmod hl hu f h⟩

end Langlands.Endoscopy.EllipticSL2
