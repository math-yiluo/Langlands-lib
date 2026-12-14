import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages
import Langlands.Analysis.Local.ProductHaarNormalization

/-! # Central averages for a product decomposition -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration GeneralLinear

variable {L A G Z : Type} [Group L] [Group A] [Group G] [CommGroup Z]
  [TopologicalSpace L] [TopologicalSpace A] [TopologicalSpace G] [TopologicalSpace Z]
  (D : L × A ≃ₜ* G) (e : Z ≃ₜ* Subgroup.center L)

private theorem center_preimage (x : Subgroup.center G) :
    (D.symm x.val).1 ∈ Subgroup.center L ∧ (D.symm x.val).2 ∈ Subgroup.center A := by
  have hx : D.symm x.val ∈ Subgroup.center (L × A) :=
    Subgroup.map_center_le_center D.symm.surjective ⟨_, x.property, rfl⟩
  rw [Subgroup.center_prod] at hx
  exact hx

/-- The center in product coordinates, with the first center parametrized by `e`. -/
def kpTraceProductCenter : Z × Subgroup.center A ≃ₜ* Subgroup.center G where
  toFun p := ⟨D ((e p.1).val, p.2.val), Subgroup.map_center_le_center D.surjective
    ⟨_, by rw [Subgroup.center_prod]; exact ⟨(e p.1).property, p.2.property⟩, rfl⟩⟩
  invFun x := (e.symm ⟨(D.symm x.val).1, (center_preimage D x).1⟩,
    ⟨(D.symm x.val).2, (center_preimage D x).2⟩)
  left_inv p := by
    apply Prod.ext
    · apply e.injective
      simp
    · exact Subtype.ext (congrArg Prod.snd (D.symm_apply_apply _))
  right_inv x := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    exact map_mul D ((e x.1).val, x.2.val) ((e y.1).val, y.2.val)
  continuous_toFun := (D.continuous.comp
    ((continuous_subtype_val.comp (e.continuous.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp
    ((D.symm.continuous.comp continuous_subtype_val).fst.subtype_mk _)).prodMk
    ((D.symm.continuous.comp continuous_subtype_val).snd.subtype_mk _)

variable [IsTopologicalGroup G] [IsTopologicalGroup A] [IsTopologicalGroup Z]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [LocallyCompactSpace Z] [SecondCountableTopology Z] [T2Space Z]
  [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
  [MeasurableSpace Z] [BorelSpace Z]

/-- One complementary factor works uniformly for all first-factor functions.
The measure of the first factor can be prescribed independently. -/
theorem kpTrace_product_average (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure]
    (ν : Measure Z) [ν.IsHaarMeasure] (χ : Subgroup.center G →* ℂˣ) (ω : Z →* ℂˣ)
    (he : ∀ z, χ (kpTraceProductCenter D e (z,1)) = ω z) (u : A → ℂ) :
    ∃ U : A → ℂ, ∀ (f : G → ℂ) (φ : L → ℂ), (∀ x y, f (D (x,y)) = φ x * u y) →
      ∀ x y, centerAverage μ χ f (D (x,y)) =
        (∫ z, φ ((e z).val * x) * (ω z : ℂ) ∂ν) * U y := by
  let E := kpTraceProductCenter D e
  let : MeasurableSpace (Subgroup.center A) := borel _
  let : BorelSpace (Subgroup.center A) := ⟨rfl⟩
  have hA : IsClosed (Subgroup.center A : Set A) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have := hA.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center A) :=
    TopologicalSpace.Subtype.secondCountableTopology (Subgroup.center A : Set A)
  have : μ.IsMulRightInvariant := ⟨fun t => by
    rw [show (· * t) = (t * ·) from funext fun s =>
      Subtype.ext (Subgroup.mem_center_iff.mp t.property s.val), map_mul_left_eq_self]⟩
  obtain ⟨ν₂, hν₂, _, _, hmap⟩ := productHaarNormalization E ν μ inferInstance inferInstance inferInstance
  refine ⟨fun y => ∫ b, u (b.val * y) * (χ (E (1,b)) : ℂ) ∂ν₂, ?_⟩
  intro f φ hf x y
  unfold centerAverage
  rw [← hmap]
  refine (integral_map_equiv E.toHomeomorph.toMeasurableEquiv
    (fun z => f (z.val * D (x,y)) * (χ z : ℂ))).trans ?_
  rw [← integral_prod_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hχ : χ (E p) = ω p.1 * χ (E (1,p.2)) := by
    rw [← he, ← map_mul, ← map_mul]
    simp [E]
  change f (D ((e p.1).val, p.2.val) * D (x,y)) * (χ (E p) : ℂ) = _
  rw [← map_mul, Prod.mk_mul_mk, hf, hχ, Units.val_mul]
  ring

section Linear

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace Fˣ] [BorelSpace Fˣ] {r : ℕ}

theorem kpTrace_gl_product_average (D : GeneralLinear r F × A ≃ₜ* G) (hr : 0 < r)
    (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure] (ν : Measure Fˣ) [ν.IsHaarMeasure]
    (χ : Subgroup.center G →* ℂˣ) (ω : Fˣ →* ℂˣ)
    (he : ∀ z, χ (kpTraceProductCenter D (scalarCenterContinuousEquiv hr) (z,1)) = ω z)
    (u : A → ℂ) :
    ∃ U : A → ℂ, ∀ (f : G → ℂ) (φ : GeneralLinear r F → ℂ), (∀ x y, f (D (x,y)) = φ x * u y) →
      ∀ x y, centerAverage μ χ f (D (x,y)) = glCentralAverage ν ω φ x * U y := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  exact kpTrace_product_average D (scalarCenterContinuousEquiv hr) μ ν χ ω he u

end Linear
end Langlands.KazhdanPatterson
