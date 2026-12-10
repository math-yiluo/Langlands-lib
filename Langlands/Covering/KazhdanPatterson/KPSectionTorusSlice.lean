import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus

/-!
# Torus slices of the sections of the Kazhdan–Patterson Eisenstein series

For a function `f` on a group `E` over `GL_r(𝔸_K)`, a subgroup `T` of the preimage of the Borel
subgroup and `g ∈ E`, the torus slice `kpSectionTorusSlice p T hT f g` is the function
`t ↦ δ_B^{1/2}(t)⁻¹ f(t g)` on `T`. It turns the section average `kpSectionAverage` into the torus
average `kpTorusAverage` (`kpSectionAverage_eq_kpTorusAverage`). In a topological group `E` with
continuous projection `p`, the slice of a continuous finite-level function transforming on the
left under `M ≤ T` by `χ δ_B^{1/2}` belongs to the space on `T` induced from `χ`, provided `T`
lies in the preimage of the diagonal torus (`kpSectionTorusSlice_mem_kpTorusInducedFunctions`).
The finite level of the slice uses that `δ_B^{1/2}` is trivial near
the identity on the elements with trivial archimedean component
(`eventually_borelHalfModulus_eq_one`), which comes from the open subgroup of the finite ideles
that are units at every place (`eventually_full_eq_one_of_val_fst_eq_one`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open Langlands.Global.PrimitiveAdelicHeight Langlands.GeneralLinear
open scoped NNReal _root_.Topology

universe u v

section Ideles

variable (K : Type u) [Field K] [NumberField K]

/-- An idele near `1` whose archimedean component is `1` has absolute value `1`: its finite
component lies in the open subgroup of ideles that are units at every finite place. -/
theorem eventually_full_eq_one_of_val_fst_eq_one :
    ∀ᶠ x : Ideles K in 𝓝 1, x.val.1 = 1 → IdeleAbsoluteValue.full K x = 1 := by
  have hc : Continuous fun x : Ideles K => (ideleProductEquiv K x).2 :=
    continuous_snd.comp (ideleProductEquiv K).continuous
  have h1 : (ideleProductEquiv K 1).2 = 1 := by simp
  have hU : ∀ᶠ x in 𝓝 (1 : Ideles K),
      (ideleProductEquiv K x).2 ∈ IdeleAbsoluteValue.allIntegral K := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [h1]
    exact (IdeleAbsoluteValue.allIntegral K).isOpen.mem_nhds
      (IdeleAbsoluteValue.allIntegral K).one_mem
  filter_upwards [hU] with x hx hx1
  have hinf : (ideleProductEquiv K x).1 = 1 := Units.ext hx1
  apply Units.ext
  change ((IdeleAbsoluteValue.infinite K (ideleProductEquiv K x).1 *
    IdeleAbsoluteValue.finite K (ideleProductEquiv K x).2 : ℝ≥0ˣ) : ℝ≥0) = 1
  rw [hinf, map_one, one_mul]
  exact IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral K _ hx

end Ideles

section Slice

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {p : E →* AdelicGL K r}

theorem coe_borelTorusEntries {H : Subgroup E} (hH : H ≤ borelTorusPreimage p) (h : H)
    (i : Fin r) :
    ((borelTorusEntries hH h i : Ideles K) : Adeles K) =
      ((p h : AdelicGL K r) : Matrix (Fin r) (Fin r) (Adeles K)) i i := by
  rw [map_eq_diagonal_borelTorusEntries hH h,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]

theorem borelTorusEntries_one {H : Subgroup E} (hH : H ≤ borelTorusPreimage p) (i : Fin r) :
    borelTorusEntries hH 1 i = 1 := by
  apply Units.ext
  rw [coe_borelTorusEntries, OneMemClass.coe_one, map_one, Units.val_one, Matrix.one_apply_eq,
    Units.val_one]

/-- `δ_B^{1/2}` is trivial near the identity on the elements of a subgroup of the preimage of the
diagonal torus whose image has trivial archimedean component, when the projection is continuous. -/
theorem eventually_borelHalfModulus_eq_one [TopologicalSpace E] (hp : Continuous p)
    {H : Subgroup E} (hH : H ≤ borelTorusPreimage p) (hB : H ≤ borelPreimage p) :
    ∀ᶠ h : H in 𝓝 1, AdelicGL.infinite K r (p h) = 1 →
      borelHalfModulus p ⟨h, hB h.2⟩ = 1 := by
  have hev : ∀ i : Fin r, ∀ᶠ h : H in 𝓝 1,
      (borelTorusEntries hH h i).val.1 = 1 →
        IdeleAbsoluteValue.full K (borelTorusEntries hH h i) = 1 := by
    intro i
    have ht : Filter.Tendsto (fun h : H => borelTorusEntries hH h i) (𝓝 1) (𝓝 1) := by
      have := (continuous_borelTorusEntries hp hH i).tendsto 1
      rwa [borelTorusEntries_one] at this
    exact ht.eventually (eventually_full_eq_one_of_val_fst_eq_one K)
  filter_upwards [Filter.eventually_all.mpr hev] with h hh hinf
  have hfull : ∀ i, IdeleAbsoluteValue.full K (borelTorusEntries hH h i) = 1 := by
    intro i
    apply hh i
    rw [coe_borelTorusEntries]
    have := congrArg (fun m : InfiniteAdelicGL K r =>
      ((m : Matrix (Fin r) (Fin r) (InfiniteAdeleRing K)) i i)) hinf
    simpa only [AdelicGL.infinite_apply, Units.val_one, Matrix.one_apply_eq] using this
  apply Units.ext
  rw [borelHalfModulus_of_map_eq_diagonal (hB h.2) (map_eq_diagonal_borelTorusEntries hH h)]
  simp only [hfull, Units.val_one, NNReal.coe_one, Real.one_rpow, Finset.prod_const_one,
    Complex.ofReal_one]

variable (p)

/-- The torus slice `t ↦ δ_B^{1/2}(t)⁻¹ f(t g)` of a function `f` on `E` at `g`, a function on a
subgroup `T` of the preimage of the Borel subgroup. -/
def kpSectionTorusSlice (T : Subgroup E) (hT : T ≤ borelPreimage p) (f : E → ℂ) (g : E) :
    T → ℂ :=
  fun t => (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹ * f ((t : E) * g)

theorem kpSectionTorusSlice_apply (T : Subgroup E) (hT : T ≤ borelPreimage p) (f : E → ℂ)
    (g : E) (t : T) :
    kpSectionTorusSlice p T hT f g t = (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹ * f ((t : E) * g) :=
  rfl

theorem borelHalfModulus_subgroup_mul (T : Subgroup E) (hT : T ≤ borelPreimage p) (x y : T) :
    (borelHalfModulus p ⟨((x * y : T) : E), hT (x * y).2⟩ : ℂ) =
      (borelHalfModulus p ⟨x, hT x.2⟩ : ℂ) * (borelHalfModulus p ⟨y, hT y.2⟩ : ℂ) := by
  have h : (⟨((x * y : T) : E), hT (x * y).2⟩ : borelPreimage p) = ⟨x, hT x.2⟩ * ⟨y, hT y.2⟩ :=
    rfl
  rw [h, map_mul, Units.val_mul]

/-- Right translation of the slice at `g` by `x ∈ T` is `δ_B^{1/2}(x)⁻¹` times the slice at
`x g`. -/
theorem kpSectionTorusSlice_mul_right (T : Subgroup E) (hT : T ≤ borelPreimage p) (f : E → ℂ)
    (g : E) (t x : T) :
    kpSectionTorusSlice p T hT f g (t * x) =
      (borelHalfModulus p ⟨x, hT x.2⟩ : ℂ)⁻¹ * kpSectionTorusSlice p T hT f ((x : E) * g) t := by
  rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul]
  simp only [Subgroup.coe_mul, mul_assoc, mul_inv]
  ring

/-- The integrand of the torus average of the slice at `g` is `δ_B^{1/2}(x)⁻¹` times the integrand
of the section average at `x g`. -/
theorem kpTorusAverageIntegrand_kpSectionTorusSlice (T H S : Subgroup E) (hT : T ≤ borelPreimage p)
    (hH : H ≤ T) (χ : H →* ℂˣ) (f : E → ℂ) (g : E) (x : T) (q : H ⧸ S.subgroupOf H) :
    kpTorusAverageIntegrand T H S hH χ (kpSectionTorusSlice p T hT f g) x q =
      (borelHalfModulus p ⟨x, hT x.2⟩ : ℂ)⁻¹ *
        kpSectionAverageIntegrand p H S (hH.trans hT) χ f ((x : E) * g) q := by
  simp only [kpTorusAverageIntegrand, kpSectionTorusSlice_apply]
  rw [borelHalfModulus_subgroup_mul]
  simp only [kpSectionAverageIntegrand, Subgroup.coe_mul, mul_assoc, mul_inv]
  ring

theorem kpTorusAverage_kpSectionTorusSlice (T H S : Subgroup E) (hT : T ≤ borelPreimage p)
    (hH : H ≤ T) (χ : H →* ℂˣ) [MeasurableSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) (f : E → ℂ) (g : E) (x : T) :
    kpTorusAverage T H S hH χ μ (kpSectionTorusSlice p T hT f g) x =
      (borelHalfModulus p ⟨x, hT x.2⟩ : ℂ)⁻¹ *
        kpSectionAverage p H S (hH.trans hT) χ μ f ((x : E) * g) := by
  simp only [kpTorusAverage, kpSectionAverage, kpTorusAverageIntegrand_kpSectionTorusSlice]
  exact integral_const_mul _ _

/-- The section average at `g` is the torus average at the identity of the slice at `g`. -/
theorem kpSectionAverage_eq_kpTorusAverage (T H S : Subgroup E) (hT : T ≤ borelPreimage p)
    (hH : H ≤ T) (χ : H →* ℂˣ) [MeasurableSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) (f : E → ℂ) (g : E) :
    kpSectionAverage p H S (hH.trans hT) χ μ f g =
      kpTorusAverage T H S hH χ μ (kpSectionTorusSlice p T hT f g) 1 := by
  rw [kpTorusAverage_kpSectionTorusSlice]
  have h1 : borelHalfModulus p ⟨((1 : T) : E), hT (1 : T).2⟩ = 1 := map_one (borelHalfModulus p)
  rw [h1]
  simp only [Units.val_one, inv_one, one_mul, OneMemClass.coe_one]

theorem kpTorusAverageIntegrand_kpSectionTorusSlice_one (T H S : Subgroup E)
    (hT : T ≤ borelPreimage p) (hH : H ≤ T) (χ : H →* ℂˣ) (f : E → ℂ) (g : E) :
    kpTorusAverageIntegrand T H S hH χ (kpSectionTorusSlice p T hT f g) 1 =
      kpSectionAverageIntegrand p H S (hH.trans hT) χ f g := by
  funext q
  rw [kpTorusAverageIntegrand_kpSectionTorusSlice]
  have h1 : borelHalfModulus p ⟨((1 : T) : E), hT (1 : T).2⟩ = 1 := map_one (borelHalfModulus p)
  rw [h1]
  simp only [Units.val_one, inv_one, one_mul, OneMemClass.coe_one]

/-- Dividing out the half-modulus in the slice leaves the inducing character on the left. -/
theorem kpSectionTorusSlice_mul_left {T M : Subgroup E} (hT : T ≤ borelPreimage p)
    (hM : M ≤ T) (χ : M →* ℂˣ) {f : E → ℂ}
    (hf : ∀ (m : M) (e : E), f (m * e) = kpSectionFactor p M (hM.trans hT) χ m * f e)
    (g : E) (m : M) (x : T) :
    kpSectionTorusSlice p T hT f g (⟨m, hM m.2⟩ * x) =
      (χ m : ℂ) * kpSectionTorusSlice p T hT f g x := by
  rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul,
    Subgroup.coe_mul, mul_assoc]
  change _ * f ((m : E) * ((x : E) * g)) = _
  rw [hf m, kpSectionFactor_apply]
  have hδm : (⟨(((⟨m, hM m.2⟩ : T) : E)), hT (hM m.2)⟩ : borelPreimage p) =
      ⟨m, (hM.trans hT) m.2⟩ := rfl
  rw [hδm]
  have h₁ : (borelHalfModulus p ⟨m, (hM.trans hT) m.2⟩ : ℂ) ≠ 0 := Units.ne_zero _
  have h₂ : (borelHalfModulus p ⟨x, hT x.2⟩ : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

variable [TopologicalSpace E] [IsTopologicalGroup E]

/-- A common finite level for a family of functions gives a common finite level
for their torus slices at any fixed point. -/
theorem kpSectionTorusSlice_eventually_rightInvariant (hp : Continuous p) {T : Subgroup E}
    (hTT : T ≤ borelTorusPreimage p) (hT : T ≤ borelPreimage p) {α : Type*}
    (f : α → E → ℂ)
    (hf : ∀ᶠ y in 𝓝 (1 : E), AdelicGL.infinite K r (p y) = 1 → ∀ i e, f i (e * y) = f i e)
    (g : E) :
    ∀ᶠ y : T in 𝓝 (1 : T), AdelicGL.infinite K r (p y) = 1 → ∀ i (x : T),
      kpSectionTorusSlice p T hT (f i) g (x * y) = kpSectionTorusSlice p T hT (f i) g x := by
  have hφ : Continuous fun y : T => g⁻¹ * (y : E) * g :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hφ1 : (fun y : T => g⁻¹ * (y : E) * g) 1 = 1 := by simp
  have hf' := (hφ.tendsto' 1 1 hφ1).eventually hf
  filter_upwards [hf', eventually_borelHalfModulus_eq_one hp hTT hT] with y h1 h2 hinf i x
  have hinf' : AdelicGL.infinite K r (p (g⁻¹ * (y : E) * g)) = 1 := by
    rw [map_mul, map_mul, map_mul, map_mul, hinf, mul_one, map_inv, map_inv, inv_mul_cancel]
  have hδy : (borelHalfModulus p ⟨y, hT y.2⟩ : ℂ) = 1 := by
    rw [h2 hinf, Units.val_one]
  have hfy := h1 hinf' i ((x : E) * g)
  have hxyg : (x : E) * g * (g⁻¹ * (y : E) * g) = (x : E) * y * g := by group
  rw [hxyg] at hfy
  rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul, hδy,
    mul_one, Subgroup.coe_mul, hfy]

/-- The slice of a continuous function of finite level that transforms on the left under a
subgroup `M ≤ T` by `χ δ_B^{1/2}` is induced from `χ`, when `T` lies in the preimage of the
diagonal torus and the projection is continuous. -/
theorem kpSectionTorusSlice_mem_kpTorusInducedFunctions (hp : Continuous p) (T M : Subgroup E)
    (hTT : T ≤ borelTorusPreimage p) (hT : T ≤ borelPreimage p) (hM : M ≤ T) (χ : M →* ℂˣ)
    {f : E → ℂ} (hfc : Continuous f) (hfl : HasFiniteLevel p f)
    (hf : ∀ (m : M) (e : E), f (m * e) = kpSectionFactor p M (hM.trans hT) χ m * f e) (g : E) :
    kpSectionTorusSlice p T hT f g ∈ kpTorusInducedFunctions p T M hM χ := by
  refine ⟨?_, ?_, kpSectionTorusSlice_mul_left p hT hM χ hf g⟩
  · have hδ := continuous_borelHalfModulus_of_le_borelTorusPreimage hp hTT hT
    exact (hδ.inv₀ fun t => Units.ne_zero _).mul
      (hfc.comp (continuous_subtype_val.mul continuous_const))
  · have h := kpSectionTorusSlice_eventually_rightInvariant p hp hTT hT
      (fun _ : Unit => f) (hfl.mono fun _ hy hinf _ e => hy hinf e) g
    exact h.mono fun _ hy hinf x => hy hinf () x

end Slice

end Langlands.KazhdanPatterson
