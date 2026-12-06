import Langlands.Automorphic.CuspidalAdmissible.ExpConjugation
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Global.AdelicGLInverseTranspose

/-! # Right translations on a covered Borel induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Filter Langlands.Global Langlands.GeneralLinear MeasureTheory NumberField
open scoped Classical ContDiff Manifold Matrix.Norms.Operator _root_.Topology

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

section Induction

variable [IsTopologicalGroup E]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 256 in
/-- A right translate of an archimedean-smooth function is archimedean-smooth.
At `e` use the slice at `e * h` composed with archimedean conjugation by `p h`. -/
theorem IsArchimedeanSmooth.rightTranslation {f : E → ℂ}
    (hf : IsArchimedeanSmooth p f) (h : E) :
    IsArchimedeanSmooth p (Whittaker.rightTranslation ℂ E h f) := by
  intro e
  obtain ⟨k, hk⟩ := hf (e * h)
  let a := AdelicGL.infinite K r (p h)
  let c : InfiniteAdelicGL K r → InfiniteAdelicGL K r := fun x => a⁻¹ * x * a
  have hsmooth : k.val ∘ c ∈ ArchimedeanGL.smoothFunctions K r := by
    change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
      (fun x : ArchimedeanGL K r => k.val (c ((archimedeanGLCoordinates K r).symm x)))
    let b := archimedeanGLCoordinates K r a
    have hb : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r)
        𝓘(ℝ, ArchimedeanMatrix K r) ∞ (fun x : ArchimedeanGL K r => b⁻¹ * x * b) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    simpa only [Function.comp_def, c, map_mul, map_inv, b,
      ContinuousMulEquiv.symm_apply_apply] using k.property.comp hb
  refine ⟨⟨k.val ∘ c, hsmooth⟩, ?_⟩
  have ht : Tendsto (fun y : E => h⁻¹ * y * h) (𝓝 1) (𝓝 1) := by
    simpa only [mul_one, inv_mul_cancel] using
      (show Continuous (fun y : E => h⁻¹ * y * h) from
        (continuous_const.mul continuous_id).mul continuous_const).tendsto (1 : E)
  filter_upwards [ht.eventually hk] with y hy x hx
  have he : p (h⁻¹ * y * h) = AdelicGL.ofInfinite K r (c x) := by
    rw [map_mul, map_mul, map_inv, hx]
    exact Langlands.Global.conj_ofInfinite K r (p h) x
  change f ((e * y) * h) = k.val (c x)
  rw [← hy (c x) he]
  simp [mul_assoc]

/-- A right translate has finite level, using the conjugate of the original
finite-level neighbourhood. -/
theorem HasFiniteLevel.rightTranslation {f : E → ℂ} (hf : HasFiniteLevel p f) (h : E) :
    HasFiniteLevel p (Whittaker.rightTranslation ℂ E h f) := by
  have ht : Tendsto (fun y : E => h⁻¹ * y * h) (𝓝 1) (𝓝 1) := by
    simpa only [mul_one, inv_mul_cancel] using
      (show Continuous (fun y : E => h⁻¹ * y * h) from
        (continuous_const.mul continuous_id).mul continuous_const).tendsto (1 : E)
  filter_upwards [ht.eventually hf] with y hy hy₁ e
  have he : AdelicGL.infinite K r (p (h⁻¹ * y * h)) = 1 := by
    simp [map_mul, map_inv, hy₁]
  change f ((e * y) * h) = f (e * h)
  simpa [mul_assoc] using hy he (e * h)

/-- Right translation preserves the space of smooth Borel-induced functions. -/
theorem rightTranslation_mem_borelInducedFunctions (U : UnipotentLiftFamily p s)
    {M : Subgroup E} (hM : M ≤ borelPreimage p) (χ : M →* ℂˣ)
    {f : E → ℂ} (hf : f ∈ borelInducedFunctions p U M hM χ) (h : E) :
    Whittaker.rightTranslation ℂ E h f ∈ borelInducedFunctions p U M hM χ := by
  obtain ⟨hc, hs, hl, hm, hu⟩ := (mem_borelInducedFunctions p U M hM χ f).mp hf
  apply (mem_borelInducedFunctions p U M hM χ _).mpr
  refine ⟨hc.comp (continuous_id.mul continuous_const), hs.rightTranslation h,
    hl.rightTranslation h, ?_, ?_⟩
  · intro m e
    change f (((m : E) * e) * h) = _
    rw [mul_assoc]
    exact hm m (e * h)
  · intro a b hab x e
    change f ((U.lift hab x * e) * h) = f (e * h)
    rw [mul_assoc]
    exact hu hab x (e * h)

/-- The right translation representation on smooth Borel-induced functions. -/
def borelInducedRightTranslation (U : UnipotentLiftFamily p s)
    {M : Subgroup E} (hM : M ≤ borelPreimage p) (χ : M →* ℂˣ) :
    Representation ℂ E (borelInducedFunctions p U M hM χ) :=
  (Whittaker.rightTranslation ℂ E).subrepresentation _ fun h _ hf =>
    rightTranslation_mem_borelInducedFunctions U hM χ hf h

end Induction

section ConstantTerm

variable [CompactSpace (AdeleQuotient K)]

omit [TopologicalSpace E] s in
/-- Right translation passes through one block average by associativity. -/
private theorem blockUnipotentAverage_rightTranslation {a b : ℕ}
    (u : AdelicBlockUnipotent K a b →* E) (f : E → ℂ) (h : E) :
    blockUnipotentAverage u (Whittaker.rightTranslation ℂ E h f) =
      Whittaker.rightTranslation ℂ E h (blockUnipotentAverage u f) := by
  funext e
  change blockUnipotentAverage u (fun g => f (g * h)) e = blockUnipotentAverage u f (e * h)
  unfold blockUnipotentAverage constantTermIntegrand
  simp only [mul_assoc]

/-- The Borel average commutes with right translation. -/
theorem borelConstantTerm_rightTranslation (U : UnipotentLiftFamily p s)
    (f : E → ℂ) (h : E) :
    borelConstantTerm U (Whittaker.rightTranslation ℂ E h f) =
      Whittaker.rightTranslation ℂ E h (borelConstantTerm U f) := by
  unfold borelConstantTerm
  induction List.finRange r generalizing f with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, blockUnipotentAverage_rightTranslation, ih]

/-- The Borel average of the zero function is zero. -/
theorem borelConstantTerm_zero (U : UnipotentLiftFamily p s) : borelConstantTerm U 0 = 0 := by
  unfold borelConstantTerm
  induction List.finRange r with
  | nil => rfl
  | cons k ks ih =>
    have hz : blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) (0 : E → ℂ) = 0 := by
      funext e
      simp [blockUnipotentAverage, constantTermIntegrand]
    simpa only [List.foldl_cons, hz] using ih

end ConstantTerm

end Langlands.Covering.GenuineAutomorphic
