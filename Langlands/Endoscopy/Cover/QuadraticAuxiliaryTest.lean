import Langlands.Endoscopy.Cover.QuadraticAuxiliaryNormalization
import Langlands.Endoscopy.Cover.QuadraticAuxiliaryLocal
import Langlands.Endoscopy.EllipticSL2.PadicRegular
import Langlands.Endoscopy.EllipticSL2.RealStability

/-! # A single test for the normalized auxiliary factors of elliptic SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 RealSheets MeasureTheory
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_moduleTopology
  extension_ring extension_t2 relative_topologicalGroup torus_isTopologicalGroup torus_t2
  torus_compact sl2_locallyCompact
attribute [local instance high] torusTopology

section General

variable {F : Type} [NontriviallyNormedField F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
  {u : Fˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r) (t : Fˣ) (L : ℂ)

/-- The auxiliary twist multiplied by the pinning and epsilon factors. -/
def scaledAuxiliaryTwist (y : (Extension d)ˣ) : ℂ :=
  normWeight d (t : F) * L * (auxiliaryTwist hr y : ℂ)

variable {u' : Fˣ} {r' : Relative d u' → ℂˣ × ℂˣ}
  (hr' : IsAuxiliaryCocycle (parity d u').ker (parity_index d u') r') (t' : Fˣ) (L' : ℂ)

theorem scaledAuxiliaryTwist_eq_iff (hL : L ^ 2 = normWeight d (-1)) :
    scaledAuxiliaryTwist hr t L = scaledAuxiliaryTwist hr' t' L' ↔
      normWeight d (t : F) * L = normWeight d (t' : F) * L' ∧
      auxiliaryCharacter hr = auxiliaryCharacter hr' := by
  constructor
  · intro h
    have he := auxiliaryScalar_ext (auxiliaryNormalization_ne_zero hL t)
      (B := normWeight d (t' : F) * L') (auxiliaryTwist hr) (auxiliaryTwist hr')
      (fun y _ => congrFun h y)
    exact ⟨he.1, inv_injective he.2⟩
  · rintro ⟨hc,hη⟩
    funext y
    rw [scaledAuxiliaryTwist, scaledAuxiliaryTwist, hc, auxiliaryTwist, hη]
    rfl

theorem scaledAuxiliaryTwist_iff_whittaker {χ χ' : (Extension d)ˣ →ₜ* ℂˣ}
    (hχ : IsChi d χ.toMonoidHom) (hχ' : IsChi d χ'.toMonoidHom)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (hu' : u' ∉ normSubgroup d)
    (v : AbsoluteValue F ℝ) (s s' : Fˣ) (hL : L ^ 2 = normWeight d (-1))
    (hL' : L' ^ 2 = normWeight d (-1)) :
    scaledAuxiliaryTwist hr t L = scaledAuxiliaryTwist hr' t' L' ↔
      auxiliaryWhittaker hχ hr s v t L = auxiliaryWhittaker hχ' hr' s' v t' L' := by
  rw [scaledAuxiliaryTwist_eq_iff hr t L hr' t' L' hL,
    auxiliaryWhittaker_eq_iff hχ hr s hl hu v t hL hu' hχ' hr' s' t' hL']

/-- Transfer for two normalizations with the same orbit measures. -/
theorem transfers_cross_mul {b : Fˣ} {m : RegularMeasures d b} {v : AbsoluteValue F ℝ}
    {f : SL(2, F) → ℂ} {g g' : Torus d → ℂ} (hl : LocalClasses d) (hb : b ∉ normSubgroup d)
    (hg : Transfers f v L t m g) (hg' : Transfers f v L' t' m g')
    (hc : Continuous g) (hc' : Continuous g') (z : Torus d) :
    normWeight d (t : F) * L * g' z = normWeight d (t' : F) * L' * g z := by
  refine congrFun (eq_of_eqOn_regular (continuous_const.mul hc') (continuous_const.mul hc) ?_) z
  intro w hw
  change _ * g' w = _ * g w
  rw [(transfers_iff_difference _ _ _ _ hl m hb _).mp hg' w hw,
    (transfers_iff_difference _ _ _ _ hl m hb _).mp hg w hw, baseFactor, baseFactor]
  ring

end General

section Real

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) [dt.IsHaarMeasure]

theorem realTransfer_cross_mul (a t a' t' : ℝˣ) (f : groupTests) (z : Torus d) :
    normWeight d (t : ℝ) * realLambda a * (realTransfer a' μ dt t' f).val z =
    normWeight d (t' : ℝ) * realLambda a' * (realTransfer a μ dt t f).val z := by
  obtain ⟨m,hm⟩ := exists_regularMeasures (-1) μ dt
  have hu := neg_one_not_norm d
  exact transfers_cross_mul t _ t' _ (localStatement.2.1 d).1 hu
    ((transfers_iff_eq_realTransfer a μ dt t hu hm f _).mpr rfl)
    ((transfers_iff_eq_realTransfer a' μ dt t' hu hm f _).mpr rfl)
    (test_continuous (coords_continuous d) _) (test_continuous (coords_continuous d) _) z

/-- One test realizes all the scaled twists and has prescribed regular stable integrals. -/
theorem exists_realWeilAuxiliaryTest (f₀ : groupTests) :
    ∃ f, SameRealRegularIntegrals μ f f₀ ∧ ∀ (a t u : ℝˣ) (r : Relative d u → ℂˣ × ℂˣ)
      (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r),
      (realWeilAuxiliaryTransfer a μ dt t hr f).val.val = scaledAuxiliaryTwist hr t (realLambda a) := by
  let C := normWeight d ((1 : ℝˣ) : ℝ) * realLambda 1
  let g : torusTests d := ⟨fun _ => C, HasCompactSupport.of_compactSpace _,
    fun _ => C, contDiff_const, rfl⟩
  obtain ⟨f,hf,he⟩ := (exists_realTransfer_fixed_regular_iff μ 1 dt 1 f₀ g).mpr (fun _ => rfl)
  refine ⟨f,hf,fun a t u r hr => ?_⟩
  funext y
  have h := realTransfer_cross_mul μ dt 1 1 a t f (hilbertMap d y)
  rw [he] at h
  have hn : C ≠ 0 := auxiliaryNormalization_ne_zero ((realLambda_sq 1).trans (weight_neg_one d).symm) 1
  change C * _ = _ * C at h
  rw [mul_comm _ C] at h
  change (realTransfer a μ dt t f).val (hilbertMap d y) * (auxiliaryTwist hr y : ℂ) = _
  rw [mul_left_cancel₀ hn h]
  rfl

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

theorem padicTransfer_cross_mul {d : F.Carrier} [Fact (¬ IsSquare d)]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
    (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
    (ψ' : NontrivialAdditiveCharacter F) (t' : F.Carrierˣ)
    (f : SchwartzBruhat (SL(2, F.Carrier))) (z : Torus d) :
    normWeight d (t : F.Carrier) * padicLambda d ψ * padicTransfer d ψ' μ dt t' f z =
    normWeight d (t' : F.Carrier) * padicLambda d ψ' * padicTransfer d ψ μ dt t f z := by
  obtain ⟨m,hm⟩ := exists_regularMeasures (padicNonNorm d) μ dt
  have hu := padicNonNorm_spec d
  exact transfers_cross_mul t _ t' _ (localStatement.1 F.Carrier d).1 hu
    ((transfers_iff_eq_padicTransfer ψ μ dt t hu hm f _).mpr rfl)
    ((transfers_iff_eq_padicTransfer ψ' μ dt t' hu hm f _).mpr rfl)
    (SchwartzBruhat.continuous _) (SchwartzBruhat.continuous _) z

/-- A finite family of distinct quadratic extensions admits one common test for
all the scaled twists, with prescribed stable regular orbital integrals. -/
theorem exists_padicWeilAuxiliaryTest {ι : Type*} [Finite ι] (d : ι → F.Carrier)
    [∀ i, Fact (¬ IsSquare (d i))] [∀ i, MeasurableSpace (Torus (d i))]
    [∀ i, BorelSpace (Torus (d i))] (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
    (hd : Pairwise fun i j => ¬ IsSquare (d i * d j)) (ψ₀ : NontrivialAdditiveCharacter F)
    (f₀ : SchwartzBruhat (SL(2, F.Carrier))) :
    ∃ f, SameRegularStableIntegrals μ f f₀ ∧ ∀ (i : ι) (ψ : NontrivialAdditiveCharacter F)
      (t u : F.Carrierˣ) (r : Relative (d i) u → ℂˣ × ℂˣ)
      (hr : IsAuxiliaryCocycle (parity (d i) u).ker (parity_index (d i) u) r),
      (padicWeilAuxiliaryTransfer μ (dt i) ψ t hr f).val.val =
        scaledAuxiliaryTwist hr t (padicLambda (d i) ψ) := by
  let C := fun i => normWeight (d i) ((1 : F.Carrierˣ) : F.Carrier) * padicLambda (d i) ψ₀
  let g : ∀ i, SchwartzBruhat (Torus (d i)) := fun i =>
    ⟨fun _ => C i, IsLocallyConstant.const _, HasCompactSupport.of_compactSpace _⟩
  obtain ⟨f,hf,he⟩ := (exists_padicTransfers_fixed_regular_iff μ d dt (fun _ => ψ₀) (fun _ => 1)
    hd f₀ g).mpr (fun _ _ => rfl)
  refine ⟨f,hf,fun i ψ t u r hr => ?_⟩
  funext y
  have h := padicTransfer_cross_mul μ (dt i) ψ₀ 1 ψ t f (hilbertMap (d i) y)
  rw [← (allPadicTransfers_iff μ (dt i) ψ₀ 1 f (g i)).mp (he i)] at h
  have hn : C i ≠ 0 := auxiliaryNormalization_ne_zero (padicLambda_sq (d i) ψ₀) 1
  change C i * _ = _ * C i at h
  rw [mul_comm _ (C i)] at h
  change padicTransfer (d i) ψ μ (dt i) t f (hilbertMap (d i) y) * (auxiliaryTwist hr y : ℂ) = _
  rw [mul_left_cancel₀ hn h]
  rfl

end Padic

end Langlands.Endoscopy.Cover.EndoscopicSL2
