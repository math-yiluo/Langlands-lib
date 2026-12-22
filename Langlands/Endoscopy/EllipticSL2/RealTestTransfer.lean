import Langlands.Endoscopy.EllipticSL2.RealTransfer
import Langlands.Analysis.SmoothCompactExtension

/-! # A linear transfer on compactly supported smooth tests of real elliptic SL₂ -/

noncomputable section

open scoped MatrixGroups ContDiff QuadraticAlgebra
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

section Tests

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : X → V)

/-- Compactly supported functions on `X` smooth in the coordinates `e`. -/
def tests : Submodule ℂ (X → ℂ) where
  carrier := {f | HasCompactSupport f ∧ ∃ F : V → ℂ, ContDiff ℝ ∞ F ∧ F ∘ e = f}
  zero_mem' := ⟨HasCompactSupport.zero, fun _ => 0, contDiff_const, rfl⟩
  add_mem' := by
    rintro f g ⟨hf,F,hF,rfl⟩ ⟨hg,G,hG,rfl⟩
    exact ⟨hf.add hg, F + G, hF.add hG, rfl⟩
  smul_mem' := by
    rintro c f ⟨hf,F,hF,rfl⟩
    exact ⟨HasCompactSupport.smul_left hf, c • F, contDiff_const.smul hF, rfl⟩

variable {e}

theorem test_continuous (he : Continuous e) (f : tests e) : Continuous f.val := by
  obtain ⟨F,hF,h⟩ := f.property.2
  rw [← h]
  exact hF.continuous.comp he

variable [FiniteDimensional ℝ V]

theorem mem_tests_iff_local (he : Continuous e) (f : X → ℂ) : f ∈ tests e ↔
    HasCompactSupport f ∧ ∀ x ∈ tsupport f, ∃ (U : Set V) (F : V → ℂ),
      IsOpen U ∧ e x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ ∀ y, e y ∈ U → f y = F (e y) := by
  constructor
  · rintro ⟨hf,F,hF,rfl⟩
    exact ⟨hf,fun _ _ => ⟨Set.univ,F,isOpen_univ,Set.mem_univ _,hF.contDiffOn,fun _ _ => rfl⟩⟩
  · rintro ⟨hf,h⟩
    obtain ⟨F,hF,_,hE⟩ := Analysis.smoothCompactExtension e f he hf h
    exact ⟨hf,F,hF,funext hE⟩

theorem exists_extension (he : Continuous e) (f : tests e) :
    ∃ F : V → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ F ∘ e = f.val := by
  obtain ⟨hc,h⟩ := (mem_tests_iff_local he f.val).mp f.property
  obtain ⟨F,hF,hK,hE⟩ := Analysis.smoothCompactExtension e f.val he hc h
  exact ⟨F,hF,hK,funext hE⟩

end Tests

/-- Tests on the group in the four half-sum and half-difference coordinates. -/
abbrev groupTests := tests matrixCoords

/-- Tests in the two real coordinates of the norm-one ellipse. -/
abbrev torusTests (d : ℝ) := tests (fun z : Torus d => (z.val.val.re, z.val.val.im))

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)

theorem existsUnique_testTransfer (f : groupTests) :
    ∃! g : torusTests d, ∀ z : Torus d, z.val.val.im ≠ 0 →
      g.val z = regularTransfer μ dt f.val AbsoluteValue.abs L t (-1) z := by
  obtain ⟨F,hF,hK,h⟩ := exists_extension matrixCoords_proper.continuous f
  change restrict F = f.val at h
  refine ⟨⟨transfer μ dt L t F, HasCompactSupport.of_compactSpace _,
    transferPlane μ dt L t F, transferPlane_smooth μ dt L t hF hK, rfl⟩, ?_, ?_⟩
  · intro z hz
    rw [← h]
    exact transfer_regular μ dt L t hF hK hz
  · intro g hg
    apply Subtype.ext
    refine eq_of_eqOn_regular (test_continuous (coords_continuous d) g)
      (transfer_continuous μ dt L t hF hK) fun z hz => ?_
    rw [hg z hz, ← h]
    exact (transfer_regular μ dt L t hF hK hz).symm

/-- Real elliptic transfer as a complex linear map on the group tests themselves. -/
def testTransfer : groupTests →ₗ[ℂ] torusTests d where
  toFun f := (existsUnique_testTransfer μ dt L t f).choose
  map_add' f g := by
    apply Subtype.ext
    refine eq_of_eqOn_regular (test_continuous (coords_continuous d) _)
      (test_continuous (coords_continuous d) _) fun z hz => ?_
    rw [(existsUnique_testTransfer μ dt L t (f + g)).choose_spec.1 z hz]
    simp only [Submodule.coe_add, Pi.add_apply, (existsUnique_testTransfer μ dt L t _).choose_spec.1 z hz]
    have he (i : Bool) : groupOrbit μ (f.val + g.val) (orbitRep z (-1) i) =
        groupOrbit μ f.val (orbitRep z (-1) i) + groupOrbit μ g.val (orbitRep z (-1) i) :=
      integral_add (integrable_groupOrbit μ hz (-1) i
        (test_continuous matrixCoords_proper.continuous f) f.property.1)
        (integrable_groupOrbit μ hz (-1) i
          (test_continuous matrixCoords_proper.continuous g) g.property.1)
    simp only [regularTransfer, ite_eq_left hz, he, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    refine eq_of_eqOn_regular (test_continuous (coords_continuous d) _)
      (test_continuous (coords_continuous d) _) fun z hz => ?_
    rw [(existsUnique_testTransfer μ dt L t (c • f)).choose_spec.1 z hz]
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      (existsUnique_testTransfer μ dt L t _).choose_spec.1 z hz]
    have he (δ : SL(2, ℝ)) : groupOrbit μ (c • f.val) δ = c * groupOrbit μ f.val δ :=
      integral_const_mul c _
    simp only [regularTransfer, ite_eq_left hz, he, Fintype.sum_bool]
    ring

theorem testTransfer_regular (f : groupTests) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    (testTransfer μ dt L t f).val z = regularTransfer μ dt f.val AbsoluteValue.abs L t (-1) z :=
  (existsUnique_testTransfer μ dt L t f).choose_spec.1 z hz

theorem testTransfer_eq (f : groupTests) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) (h : restrict F = f.val) :
    (testTransfer μ dt L t f).val = transfer μ dt L t F := by
  refine eq_of_eqOn_regular (test_continuous (coords_continuous d) _)
    (transfer_continuous μ dt L t hF hK) fun z hz => ?_
  rw [testTransfer_regular μ dt L t f hz, ← h, transfer_regular μ dt L t hF hK hz]

theorem testTransfer_inv (f : groupTests) (z : Torus d) :
    (testTransfer μ dt L t f).val z⁻¹ = (testTransfer μ dt L t f).val z := by
  obtain ⟨F,hF,hK,h⟩ := exists_extension matrixCoords_proper.continuous f
  rw [testTransfer_eq μ dt L t f hF hK h, transfer_inv μ dt L t hF hK z]

theorem transfers_iff_eq_testTransfer {u : ℝˣ} (hu : u ∉ normSubgroup d)
    {m : RegularMeasures d u} (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (f : groupTests) (g : torusTests d) :
    Transfers f.val AbsoluteValue.abs L t m g.val ↔ g = testTransfer μ dt L t f := by
  obtain ⟨F,hF,hK,hE⟩ := exists_extension matrixCoords_proper.continuous f
  change restrict F = f.val at hE
  rw [← Subtype.val_inj, testTransfer_eq μ dt L t f hF hK hE, ← hE,
    transfers_iff μ dt L t hu h hF hK (test_continuous (coords_continuous d) g)]

theorem exists_testTransfer [BorelSpace (Torus d)] [dt.IsHaarMeasure] :
    ∃ m : RegularMeasures d (-1), (∀ z hz, CompatibleOrbits μ dt (m z hz)) ∧
      ∀ (f : groupTests) (g : torusTests d),
        Transfers f.val AbsoluteValue.abs L t m g.val ↔ g = testTransfer μ dt L t f := by
  obtain ⟨m,h⟩ := exists_regularMeasures (-1) μ dt
  exact ⟨m,h,transfers_iff_eq_testTransfer μ dt L t (neg_one_not_norm d) h⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets
