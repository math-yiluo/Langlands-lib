import Langlands.Endoscopy.EllipticSL2.RowTests
import Langlands.Endoscopy.EllipticSL2.PadicTransfer

/-! # Image of transfer to one nonarchimedean elliptic torus in SL₂ -/

noncomputable section

open scoped MatrixGroups NNReal
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_compact sl2_locallyCompact torus_isTopologicalGroup

section Smooth

variable {F : Type} [NontriviallyNormedField F] {d : F}

/-- Multiply group tests by a function of the matrix trace. -/
def traceMul (φ : SchwartzBruhat F) : Module.End ℂ (SchwartzBruhat (SL(2, F))) where
  toFun f := ⟨fun δ => φ δ.val.trace * f δ,
    (φ.locallyConstant.comp_continuous (show Continuous (fun δ : SL(2, F) => δ.val.trace) from
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace)).comp₂
      f.locallyConstant (· * ·), f.hasCompactSupport.mul_left⟩
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_left_comm _ _ _

@[simp] theorem traceMul_apply (φ : SchwartzBruhat F) (f : SchwartzBruhat (SL(2, F)))
    (δ : SL(2, F)) : traceMul φ f δ = φ δ.val.trace * f δ := rfl

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F)))

omit [BorelSpace (SL(2, F))] in
theorem groupOrbit_traceMul (φ : SchwartzBruhat F) (f : SchwartzBruhat (SL(2, F)))
    (δ : SL(2, F)) : groupOrbit μ (traceMul φ f) δ = φ δ.val.trace * groupOrbit μ f δ := by
  simp only [groupOrbit, traceMul_apply, trace_conjugate, integral_const_mul]

variable [ProperSpace F] [CharZero F] [Fact (¬ IsSquare d)] [μ.IsHaarMeasure]
  [MeasurableSpace (Torus d)] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)
  {v : AbsoluteValue F ℝ} {u : Fˣ} (hv : Continuous v) (hna : IsNonarchimedean v)
  (hmod : ∀ a : Fˣ, ((distribHaarChar F a : ℝ≥0) : ℝ) = v a)
  (hl : LocalClasses d) (hu : u ∉ normSubgroup d)

theorem smoothTransfer_traceMul (φ : SchwartzBruhat F) (f : SchwartzBruhat (SL(2, F)))
    (z : Torus d) : smoothTransfer μ dt L t hv hna hmod hl hu (traceMul φ f) z =
      φ (torusTrace z) * smoothTransfer μ dt L t hv hna hmod hl hu f z := by
  let T := smoothTransfer μ dt L t hv hna hmod hl hu
  refine congrFun (eq_of_eqOn_regular (T (traceMul φ f)).continuous
    ((φ.continuous.comp (continuous_torusTrace d)).mul (T f).continuous) ?_) z
  intro w hw
  dsimp only [T, Pi.mul_apply, Function.comp_apply, torusTrace]
  rw [smoothTransfer_apply μ dt L t hv hna hmod hl hu _ hw,
    smoothTransfer_apply μ dt L t hv hna hmod hl hu f hw,
    regularTransfer_expand μ dt L t hl hu hw, regularTransfer_expand μ dt L t hl hu hw,
    groupOrbit_traceMul, groupOrbit_traceMul, orbitRep_trace, orbitRep_trace]
  ring

variable [TotallyDisconnectedSpace F] [dt.IsHaarMeasure]

theorem exists_smoothTransfer_one (hL : L ≠ 0) :
    ∃ f, ∀ z : Torus d, smoothTransfer μ dt L t hv hna hmod hl hu f z = 1 := by
  obtain ⟨f,c,hc,he⟩ := exists_uniform_difference μ hl hu hmod
  let C := normWeight d (t : F) * L * (Real.sqrt (v (4 * d)) : ℂ) * c / (dt.real Set.univ : ℂ)
  have hC : C ≠ 0 := by
    have ht : normWeight d (t : F) ≠ 0 := by
      intro h
      simpa [h] using normWeight_sq (d := d) t.ne_zero
    have hd : d ≠ 0 := fun h => (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero)
    have hr := Real.sqrt_pos.mpr (v.pos (mul_ne_zero (by norm_num : (4 : F) ≠ 0) hd))
    have hm : 0 < dt.real Set.univ := measureReal_univ_pos
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hL)
      (Complex.ofReal_ne_zero.mpr hr.ne')) hc) (Complex.ofReal_ne_zero.mpr hm.ne')
  have hf : (smoothTransfer μ dt L t hv hna hmod hl hu f : Torus d → ℂ) = fun _ => C := by
    refine eq_of_eqOn_regular (smoothTransfer μ dt L t hv hna hmod hl hu f).continuous
      continuous_const fun w hw => ?_
    rw [smoothTransfer_apply μ dt L t hv hna hmod hl hu f hw,
      regularTransfer_fixedEntry μ dt L t hl hu hw, he w hw]
  refine ⟨C⁻¹ • f, fun z => ?_⟩
  rw [map_smul]
  change C⁻¹ * smoothTransfer μ dt L t hv hna hmod hl hu f z = 1
  rw [congrFun hf z, inv_mul_cancel₀ hC]

theorem range_smoothTransfer (hL : L ≠ 0) :
    LinearMap.range (smoothTransfer μ dt L t hv hna hmod hl hu) = evenTests d := by
  obtain ⟨f,hf⟩ := exists_smoothTransfer_one μ dt L t hv hna hmod hl hu hL
  apply Submodule.ext
  intro g
  constructor
  · rintro ⟨b,rfl⟩
    exact smoothTransfer_inv μ dt L t hv hna hmod hl hu b
  · intro h
    obtain ⟨φ,hφ⟩ := exists_trace_test g g.locallyConstant h
    refine ⟨traceMul φ f, Subtype.ext (funext fun z => ?_)⟩
    rw [smoothTransfer_traceMul, hf, mul_one, hφ]

end Smooth

attribute [local instance] LocalGalois.localNormedField

section Local

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (d : F) [Fact (¬ IsSquare d)]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (L : ℂ) (t : Fˣ)

theorem range_nonarchimedeanTransfer (hL : L ≠ 0) :
    LinearMap.range (nonarchimedeanTransfer d μ dt L t) = evenTests d := by
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact range_smoothTransfer μ dt L t (Plancherel.continuous_residueNormalizedAbsoluteValue F)
    (residueNormalizedAbsoluteValue_add_le_max F)
    (HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F)
    (localStatement.1 F d).1 (exists_nonNorm (localStatement.1 F d).1).choose_spec hL

end Local

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier


variable (d : F.Carrier) [Fact (¬ IsSquare d)] (ψ : NontrivialAdditiveCharacter F)

theorem padicLambda_ne_zero : padicLambda d ψ ≠ 0 := by
  intro h
  have hn := normWeight_sq (d := d) (neg_ne_zero.mpr (one_ne_zero : (1 : F.Carrier) ≠ 0))
  rw [← padicLambda_sq d ψ, h] at hn
  norm_num at hn

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (t : F.Carrierˣ)

theorem range_padicTransfer [dt.IsHaarMeasure] :
    LinearMap.range (padicTransfer d ψ μ dt t) = evenTests d :=
  range_nonarchimedeanTransfer d μ dt _ t (padicLambda_ne_zero d ψ)

end Padic

end Langlands.Endoscopy.EllipticSL2
