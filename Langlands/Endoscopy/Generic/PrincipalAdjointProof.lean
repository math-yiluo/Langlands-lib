import Langlands.Endoscopy.Generic.PrincipalAdjoint
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Transport of the measures in the principal comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis QuotientIntegration MulAction Tempered Hecke Filter ActionOrbital
open scoped _root_.Topology NNReal

universe g i v o k z p

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {Y : Type z} [TopologicalSpace Y] [MulAction G Y]

theorem OrbitTransport.measure {A B : OrbitTerm μ Y} {c : G ≃ₜ* G} {h : G}
    (ht : OrbitTransport A B c h) :
    letI := A.space
    letI := B.space
    ∃ e : LeftQuotient (stabilizer G A.x) ≃ₜ LeftQuotient (stabilizer G B.x),
      MeasurePreserving e A.ν B.ν ∧ ∀ j, e (Quotient.mk _ j) = Quotient.mk _ (h * c j) := by
  let := A.space
  let := A.borel
  let := B.space
  let := B.borel
  let H := stabilizer G A.x
  let K := stabilizer G B.x
  obtain ⟨hk, α, hα, hconj, hμ, mH, bH, mK, bK, ds, hs, hs', dt, ht, ht', hd, hA, hB⟩ := ht
  let q : LeftQuotient H ≃ₜ LeftQuotient K :=
    Homeomorph.Quotient.congr α.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ H ↔ α y * (α x)⁻¹ ∈ K
      rw [← map_inv, ← map_mul, hα])
  have hp := isCompatible_map_equiv α H K (subgroupContinuousMulEquiv α H K hα)
    (fun _ => rfl) q (fun _ => rfl) μ ds A.ν hA
  subst dt
  rw [hμ] at hp
  have hm : MeasurePreserving q A.ν B.ν := ⟨q.continuous.measurable, hp.unique hk hB⟩
  refine ⟨q.trans (rightTranslate K h), (hB.right_invariant h).comp hm, fun j => ?_⟩
  change Quotient.mk _ (α j * h) = _
  rw [hconj]

private theorem GroupRowAction.invariant {R : OrbitRow μ Y} {v : R.Classes} {c : G ≃ₜ* G}
    (hc : GroupRowAction R v c) (f : SchwartzBruhat G) :
    R.groupValue v (TestFunction.pullback c.toHomeomorph f) = R.groupValue v f := by
  obtain ⟨σ, hσ⟩ := hc
  rw [OrbitRow.groupValue, OrbitRow.groupValue]
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  obtain ⟨hw, h, hγ, ht⟩ := hσ j
  let := (R.term j).space
  let := (R.term j).borel
  let := (R.term (σ j)).space
  let := (R.term (σ j)).borel
  obtain ⟨e, he, heq⟩ := ht.measure
  rw [hw, OrbitTerm.GroupClass.integral, OrbitTerm.GroupClass.integral,
    ← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    rw [heq]
    change f (c (g⁻¹ * (v j).γ * g)) = f ((h * c g)⁻¹ * (v (σ j)).γ * (h * c g))
    simp only [map_mul, map_inv, hγ, mul_inv_rev, mul_assoc]
end

private theorem preservesVolume {F Y : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup Y]
    [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]
    (β : LinearMap.BilinForm F Y) (hn : β.Nondegenerate) (E : Y ≃L[F] Y)
    (h : ∀ x y, β (E x) (E y) = β x y) : MeasurePreserving E μ μ := by
  let i := β.toDual hn
  let e := E.toLinearEquiv
  have hi : e.toLinearMap.dualMap.comp (i.conj e.toLinearMap) = LinearMap.id := by
    ext L x
    change β (E (i.symm L)) (E x) = L x
    rw [h]
    exact congrArg (fun z : Module.Dual F Y => z x) (i.apply_symm_apply L)
  have hd := congrArg LinearMap.det hi
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj] at hd
  let d := LinearEquiv.det e
  have hdd : d * d = 1 := by
    apply Units.ext
    simpa only [d, Units.val_mul, LinearEquiv.coe_det, Units.val_one] using hd
  let χ : Fˣ →* ℝ≥0 := distribHaarChar F
  have hχ : χ d = 1 := by
    have hs : χ d * χ d = 1 := by rw [← map_mul, hdd, map_one]
    apply NNReal.eq
    have hr : (χ d : ℝ) * (χ d : ℝ) = 1 := by exact_mod_cast hs
    exact (mul_self_inj_of_nonneg (χ d).coe_nonneg zero_le_one).mp (by simpa using hr)
  refine ⟨E.continuous.measurable, ?_⟩
  change μ.map e = μ
  rw [map_linearEquiv_addHaar, show distribHaarChar F d = 1 from hχ, inv_one, one_smul]

theorem principalAdjoint : PrincipalAdjointStatement.{g,i,v,o,k,z,p} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ μ _ I π O _ A c E σ N hnear hβ hact hx hN hr
    Z _ _ P SO proj hSO t C hC M τ
  have hFourier (f : SchwartzBruhat A.Y) : M.fourier (τ f) = τ (M.fourier f) := by
    ext y
    let K : A.Y → ℂ := fun x => ψ.complex (A.β (E y) x) * f x
    change (∫ x, ψ.complex (A.β y x) * f (E x) ∂A.dY.measure) = ∫ x, K x ∂A.dY.measure
    have hp := preservesVolume A.dY.measure A.β A.nondeg E hβ
    rw [← hp.integral_comp E.toHomeomorph.toMeasurableEquiv.measurableEmbedding K]
    apply integral_congr_ae
    filter_upwards with x
    simp only [K, hβ]
  refine ⟨?_, ?_, ?_⟩
  · intro r f
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hFourier]
    let φ := M.fourier f
    change A.D.regular r (τ φ) = A.D.regular (σ r) φ
    obtain ⟨h, horb, ht⟩ := hr r
    let := (N r).space
    let := (N r).borel
    let := (N (σ r)).space
    let := (N (σ r)).borel
    obtain ⟨e, he, heq⟩ := ht.measure
    rw [hN, hN]
    change (∫ q, orbitFunction G (N r).x (τ φ) q ∂(N r).ν) =
      ∫ q, orbitFunction G (N (σ r)).x φ q ∂(N (σ r)).ν
    rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h j =>
      rw [heq]
      change φ (E (j⁻¹ • (N r).x)) = φ ((h * c j)⁻¹ • (N (σ r)).x)
      rw [hx, hx, hact, horb, map_inv, mul_inv_rev, mul_smul]
  · intro f
    have ht : A.e.target ∈ 𝓝 (1 : G) :=
      A.e.open_target.mem_nhds (A.one ▸ A.e.map_source A.zero)
    have hc : Tendsto c (𝓝 (1 : G)) (𝓝 1) := by
      simpa only [map_one] using (show Continuous c from c.continuous).tendsto (1 : G)
    have hc' : Tendsto c.symm (𝓝 (1 : G)) (𝓝 1) := by
      simpa only [map_one] using (show Continuous c.symm from c.symm.continuous).tendsto (1 : G)
    let V := {x : G | x ∈ A.e.target ∧ c x ∈ A.e.target ∧ E (A.e.symm x) = A.e.symm (c x)}
    have hv : V ∈ 𝓝 (1 : G) := inter_mem ht (inter_mem (hc ht) hnear)
    filter_upwards [hC.1 (τ f), hC.1 f, hC.2 (τ f) V hv, hC.2 f (c.symm ⁻¹' V) (hc' hv)]
      with n hτ hf hs hs'
    ext x
    change C n (τ f) x = C n f (c x)
    by_cases h : x ∈ V
    · obtain ⟨ha, hb, he⟩ := h
      have h₁ := hτ.2.2 (A.e.symm x) (A.e.map_target ha)
      have h₂ := hf.2.2 (A.e.symm (c x)) (A.e.map_target hb)
      rw [A.e.right_inv ha] at h₁
      rw [A.e.right_inv hb] at h₂
      rw [h₁, h₂]
      change _ * f (E (((t n ^ 2)⁻¹ : Fˣ) • A.e.symm x)) =
        _ * f (((t n ^ 2)⁻¹ : Fˣ) • A.e.symm (c x))
      simp only [Units.smul_def, map_smul, he]
    · have hcx : c x ∉ c.symm ⁻¹' V := by simpa using h
      exact (Function.notMem_support.mp (mt (@hs x) h)).trans
        (Function.notMem_support.mp (mt (@hs' (c x)) hcx)).symm
  · intro i f
    obtain ⟨R, v, hv, hval⟩ := hSO i
    rw [hval, hval, hv.invariant]

end Langlands.Endoscopy.Generic
