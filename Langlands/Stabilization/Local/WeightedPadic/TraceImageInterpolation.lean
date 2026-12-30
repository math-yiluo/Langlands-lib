import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Simultaneous interpolation on the elliptic quotient -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}

private theorem independent (hΓ : FullLattice Γ) :
    LinearIndependent ℂ (phase (Λ := Γ)) := by
  let χ : Γ → (Multiplicative (RealTorus Γ) →* ℂ) := fun y =>
    { toFun := fun s => phase y s.toAdd
      map_one' := by
        change phase y (QuotientAddGroup.mk (0 : B →ₗ[ℝ] ℝ)) = 1
        rw [phase_mk]
        simp
      map_mul' := fun s t => phase_add y s.toAdd t.toAdd }
  have hi : Function.Injective χ := by
    intro x y h
    by_contra hne
    obtain ⟨σ, ⟨hσ, hprob⟩, _⟩ := (spectralMeasure Γ hΓ).2.2.1
    have he : phase (x - y) = phase (y - y) := by
      funext s
      rw [← phase_sub_height, ← phase_sub_height]
      exact congrArg (phase (-y) s * ·) (DFunLike.congr_fun h (Multiplicative.ofAdd s))
    have hz := congrArg (fun f : RealTorus Γ → ℂ => ∫ t, f t ∂σ) he
    simp only [integral_phase hΓ, sub_eq_zero, ite_eq_right hne, ite_true, zero_ne_one] at hz
  exact (linearIndependent_monoidHom (Multiplicative (RealTorus Γ)) ℂ).comp χ hi

/-- A linear extractor for the finitely supported coefficients on polynomial
functions. Its values off the polynomial subspace are immaterial. -/
def phaseCoefficients (Γ : AddSubgroup B) : (RealTorus Γ → ℂ) →ₗ[ℂ] (Γ →₀ ℂ) :=
  (Finsupp.linearCombination ℂ (phase (Λ := Γ))).leftInverse

private theorem reconstruct (hΓ : FullLattice Γ) {q : RealTorus Γ → ℂ} (hq : q ∈ phaseSpan Γ) :
    Finsupp.linearCombination ℂ phase (phaseCoefficients Γ q) = q := by
  change q ∈ Submodule.span ℂ (Set.range (phase (Λ := Γ))) at hq
  rw [← Finsupp.range_linearCombination] at hq
  obtain ⟨c, rfl⟩ := hq
  unfold phaseCoefficients
  rw [LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (independent hΓ).finsuppLinearCombination_injective)]

private theorem coefficient_phase (hΓ : FullLattice Γ) (x : Γ) :
    phaseCoefficients Γ (phase x) = Finsupp.single x 1 := by
  have h : Finsupp.linearCombination ℂ phase (Finsupp.single x 1) = phase x := by simp
  unfold phaseCoefficients
  rw [← h, LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (independent hΓ).finsuppLinearCombination_injective)]

private theorem coefficient_shift (hΓ : FullLattice Γ) (s : RealTorus Γ) (y : Γ)
    {q : RealTorus Γ → ℂ} (hq : q ∈ phaseSpan Γ) :
    phaseCoefficients Γ (fun t => phase (-y) s * q (s + t)) y = phaseCoefficients Γ q y := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨x, rfl⟩ := hq
    have he : (fun t => phase (-y) s * phase x (s + t)) = phase (x - y) s • phase x := by
      funext t
      simp only [phase_add, ← phase_sub_height, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [he, map_smul, coefficient_phase hΓ, Finsupp.smul_apply]
    by_cases h : x = y
    · simp [h, phase]
    · simp [h]
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    rfl
  | add q r _ _ hq hr =>
    simp only [Pi.add_apply, mul_add, ← Pi.add_def, map_add, Finsupp.add_apply, hq, hr]
  | smul c q _ hq =>
    simp only [Pi.smul_apply, mul_smul_comm, ← Pi.smul_def, map_smul, Finsupp.smul_apply, hq]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} (e : Weighted.HeightImage M.α ≃+ Γ)

private def modulation (s : RealTorus Γ) : Module.End ℂ (Dist M) :=
  (multiply e (fun z => phase z s)).dualMap

private def polynomial (a : Dist M →ₗ[ℂ] ℂ) : Dist M →ₗ[ℂ] (RealTorus Γ → ℂ) :=
  LinearMap.pi fun s => a.comp (modulation e s)

private theorem mod_trace (τ : TemperedOmega.{u} M) (s : RealTorus Γ) :
    modulation e s τ.trace = τ.traceAt e s := by
  apply LinearMap.ext
  intro f
  symm
  unfold TemperedOmega.traceAt
  exact imaginaryTrace_eq_heightMultiply _ _ _ _ _ _ _ _ _

private theorem mod_add (x : Dist M) (s t : RealTorus Γ) :
    modulation e t (modulation e s x) = modulation e (s + t) x := by
  apply LinearMap.ext
  intro f
  apply congrArg x
  apply Subtype.ext
  funext g
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (D.height g) s * (phase (D.height g) t * f g) = phase (D.height g) (s + t) * f g
  rw [phase_add, mul_assoc]

private def weight (x : Dist M) (y : Γ) : (Γ → ℂ) →ₗ[ℂ] Dist M where
  toFun p := (multiply e (fun z => p (z - y))).dualMap x
  map_add' p q := by
    apply LinearMap.ext
    intro f
    change x _ = x _ + x _
    rw [← map_add]
    apply congrArg x
    apply Subtype.ext
    funext g
    let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
    change (p (D.height g - y) + q (D.height g - y)) * f g = p (D.height g - y) * f g + q (D.height g - y) * f g
    rw [add_mul]
  map_smul' c p := by
    apply LinearMap.ext
    intro f
    change x _ = c • x _
    rw [← map_smul]
    apply congrArg x
    apply Subtype.ext
    funext g
    let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
    change (c • p (D.height g - y)) * f g = c • (p (D.height g - y) * f g)
    rw [smul_mul_assoc]

private theorem weight_phase (x : Dist M) (y : Γ) (s : RealTorus Γ) :
    weight e x y (fun z => phase z s) = phase (-y) s • modulation e s x := by
  apply LinearMap.ext
  intro f
  change x _ = phase (-y) s • x _
  rw [← map_smul]
  apply congrArg x
  apply Subtype.ext
  funext g
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (D.height g - y) s * f g = phase (-y) s * (phase (D.height g) s * f g)
  rw [← phase_sub_height, mul_assoc]

private theorem weight_coefficient (hΓ : FullLattice Γ) (y : Γ) (a : Dist M →ₗ[ℂ] ℂ)
    (x : Dist M) (hx : polynomial e a x ∈ phaseSpan Γ) {p : Γ → ℂ}
    (hp : p ∈ Submodule.span ℂ (Set.range fun s : RealTorus Γ => fun z => phase z s)) :
    phaseCoefficients Γ (polynomial e a (weight e x y p)) y =
      p 0 * phaseCoefficients Γ (polynomial e a x) y := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨s, rfl⟩ := hp
    rw [weight_phase]
    have he : polynomial e a (phase (-y) s • modulation e s x) =
        fun t => phase (-y) s * polynomial e a x (s + t) := by
      funext t
      change a (modulation e t _) = _
      rw [map_smul, map_smul, mod_add]
      rfl
    rw [he, coefficient_shift hΓ s y hx]
    simp [phase]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, Pi.add_apply, add_mul]
  | smul c p _ hp => simp only [map_smul, Finsupp.smul_apply, hp, Pi.smul_apply, smul_mul_assoc]

private def sliceAt (y : Γ) : Module.End ℂ (Tests M) :=
  multiply e (fun t => if t = y then 1 else 0)

omit [Module ℝ B] in
private theorem move_slice (y t : Γ) (z : rationalPoints M.G)
    (hz : e ((Weighted.twistedHeight M.α).height z) = t - y) (f : Tests M) :
    sliceAt e y (GroupAction.leftTests z⁻¹ f) = GroupAction.leftTests z⁻¹ (sliceAt e t f) := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  apply Subtype.ext
  funext g
  change (if D.height g = y then (1 : ℂ) else 0) * f ((z⁻¹)⁻¹ * g) =
    (if D.height ((z⁻¹)⁻¹ * g) = t then (1 : ℂ) else 0) * f ((z⁻¹)⁻¹ * g)
  have he : D.height (z * g) = t - y + D.height g := by
    rw [← hz]
    change D.origin + D.linear (Additive.ofMul z + Additive.ofMul g) =
      e (0 + (Weighted.twistedHeight M.α).linear (Additive.ofMul z)) +
      (D.origin + D.linear (Additive.ofMul g))
    rw [map_add, zero_add, add_left_comm]
    rfl
  simp only [inv_inv, he, sub_add, sub_eq_self, sub_eq_zero, eq_comm (a := y)]

omit [Module ℝ B] in
private theorem weight_vanish (W : Submodule ℂ (Tests M))
    (hzW : ∀ f ∈ W, ∀ z ∈ Subgroup.center (rationalPoints M.G), GroupAction.leftTests z f ∈ W)
    (y : Γ) (x : Dist M) (hx : ∀ f ∈ W, x (sliceAt e y f) = 0)
    (p : Γ → ℂ) (hperiod : ∀ t, p t ≠ 0 → ∃ z ∈ Subgroup.center (rationalPoints M.G),
      e ((Weighted.twistedHeight M.α).height z) = t ∧ ∀ f, x (GroupAction.leftTests z f) = x f)
    (f : Tests M) (hf : f ∈ W) : weight e x y p f = 0 := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  obtain ⟨A, _, hA⟩ := heightMultiply_expansion D.linear D.loc D.origin f y
  change x (heightMultiply D.linear D.loc D.origin (fun t => p (t - y)) f) = 0
  rw [hA, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [map_smul]
  change p (t - y) • x (sliceAt e t f) = 0
  by_cases h : p (t - y) = 0
  · rw [h, zero_smul]
  obtain ⟨z, hz, he, hi⟩ := hperiod (t - y) h
  have h0 := hx _ (hzW f hf z⁻¹ (Subgroup.inv_mem _ hz))
  rw [move_slice e y t z he] at h0
  have hh := hi (GroupAction.leftTests z⁻¹ (sliceAt e t f))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hh
  rw [hh, h0, smul_zero]

private theorem weight_mem (x : Dist M) (y : Γ)
    (hx : ∀ s, modulation e s x ∈ traceSpan.{u} M e) {p : Γ → ℂ}
    (hp : p ∈ Submodule.span ℂ (Set.range fun s : RealTorus Γ => fun z => phase z s))
    (t : RealTorus Γ) : modulation e t (weight e x y p) ∈ traceSpan.{u} M e := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨s, rfl⟩ := hp
    rw [weight_phase, map_smul, mod_add]
    exact Submodule.smul_mem _ _ (hx _)
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add p q _ _ ip iq => rw [map_add, map_add]; exact Submodule.add_mem _ ip iq
  | smul c p _ ip => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ ip

private theorem finite_interpolation {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℕ} (d : Fin k → Module.Dual ℂ V) (a : Module.Dual ℂ (Module.Dual ℂ V)) :
    ∃ v, ∀ i, d i v = a (d i) := by
  let S := Submodule.span ℂ (Set.range d)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range d)
  have hs : Function.Surjective S.subtype.flip :=
    (LinearMap.flip_surjective_iff₁ (B := S.subtype)).mpr S.injective_subtype
  obtain ⟨v, hv⟩ := hs (a.comp S.subtype)
  exact ⟨v, fun i => LinearMap.congr_fun hv
    ⟨d i, Submodule.subset_span (Set.mem_range_self i)⟩⟩

private theorem interpolate_on_subspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Type*} [AddCommGroup U] [Module ℂ U] {k : ℕ}
    (τ : Fin k → Module.Dual ℂ V) (a : Module.Dual ℂ (Module.Dual ℂ V))
    (L : U →ₗ[ℂ] V)
    (ha : ∀ x ∈ Submodule.span ℂ (Set.range τ), (∀ f, x (L f) = 0) → a x = 0) :
    ∃ f, ∀ i, τ i (L f) = a (τ i) := by
  let S := Submodule.span ℂ (Set.range τ)
  let d : S →ₗ[ℂ] Module.Dual ℂ U := L.dualMap.comp S.subtype
  have hc : a.comp S.subtype ∈ LinearMap.range d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    exact ha x.val x.property (LinearMap.congr_fun (LinearMap.mem_ker.mp hx))
  obtain ⟨b, hb⟩ := hc
  let r : Fin k → S := fun i => ⟨τ i, Submodule.subset_span (Set.mem_range_self i)⟩
  obtain ⟨f, hf⟩ := finite_interpolation (V := U) (fun i => d (r i)) b
  exact ⟨f, fun i => (hf i).trans (LinearMap.congr_fun hb (r i))⟩

variable {k : ℕ} (τ : Fin k → TemperedOmega.{u} M)

private theorem modulation_apply (s : RealTorus Γ) (x : Dist M) (f : Tests M) :
    modulation e s x f = x (multiply e (fun z => phase z s) f) := rfl

private theorem polynomial_apply (a : Dist M →ₗ[ℂ] ℂ) (x : Dist M) (s : RealTorus Γ) :
    polynomial e a x s = a (modulation e s x) := rfl

private theorem span_polynomial (a : Dist M →ₗ[ℂ] ℂ)
    (hpoly : ∀ i, polynomial e a (τ i).trace ∈ phaseSpan Γ)
    (x : Dist M) (hmem : x ∈ Submodule.span ℂ (Set.range fun i => (τ i).trace))
    : polynomial e a x ∈ phaseSpan Γ := by
  let S := Submodule.span ℂ (Set.range fun i => (τ i).trace)
  have hs : S ≤ Submodule.comap (polynomial e a) (phaseSpan Γ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_comap.mpr (hpoly i)
  exact Submodule.mem_comap.mp (hs hmem)

private theorem span_modulation
    (x : Dist M) (hmem : x ∈ Submodule.span ℂ (Set.range fun i => (τ i).trace))
    (s : RealTorus Γ) : modulation e s x ∈ traceSpan.{u} M e := by
  let S := Submodule.span ℂ (Set.range fun i => (τ i).trace)
  have hs : S ≤ Submodule.comap (modulation e s) (traceSpan.{u} M e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.mem_comap.mpr
    rw [mod_trace]
    exact Submodule.subset_span (Set.mem_range.mpr ⟨(τ i,s), rfl⟩)
  exact Submodule.mem_comap.mp (hs hmem)

omit [Module ℝ B] in
private theorem span_vanish (W : Submodule ℂ (Tests M))
    (hzW : ∀ f ∈ W, ∀ z ∈ Subgroup.center (rationalPoints M.G), GroupAction.leftTests z f ∈ W)
    (p : Γ → ℂ) (hperiod : ∀ t, p t ≠ 0 → ∃ z ∈ Subgroup.center (rationalPoints M.G),
      e ((Weighted.twistedHeight M.α).height z) = t ∧
      ∀ i f, (τ i).trace (GroupAction.leftTests z f) = (τ i).trace f)
    (y : Γ) (x : Dist M) (hmem : x ∈ Submodule.span ℂ (Set.range fun i => (τ i).trace))
    (hz : ∀ f ∈ W, x (sliceAt e y f) = 0) : ∀ f ∈ W, weight e x y p f = 0 := by
  apply weight_vanish e W hzW y x hz p
  intro t ht
  obtain ⟨z, hzc, he, hzi⟩ := hperiod t ht
  refine ⟨z, hzc, he, ?_⟩
  intro f
  clear hz
  induction hmem using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hzi i f
  | zero => rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

private theorem weighted_polynomial_zero (a : Dist M →ₗ[ℂ] ℂ) (ha : ∀ x ∈ proper.{u} M, a x = 0)
    (W : Submodule ℂ (Tests M)) (hmW : ∀ f ∈ W, ∀ b, multiply e b f ∈ W)
    (hsep : ∀ x ∈ traceSpan.{u} M e, (∀ f ∈ W, x f = 0) → x ∈ proper.{u} M)
    (d : Dist M) (hd : ∀ t, modulation e t d ∈ traceSpan.{u} M e) (hw : ∀ f ∈ W, d f = 0) :
    polynomial e a d = 0 := by
  funext t
  rw [polynomial_apply, Pi.zero_apply]
  apply ha _ (hsep _ (hd t) ?_)
  intro f hf
  rw [modulation_apply]
  exact hw _ (hmW f hf (fun z => phase z t))

private theorem coefficient_zero (hΓ : FullLattice Γ)
    (a : Dist M →ₗ[ℂ] ℂ) (ha : ∀ x ∈ proper.{u} M, a x = 0)
    (hpoly : ∀ i, polynomial e a (τ i).trace ∈ phaseSpan Γ)
    (W : Submodule ℂ (Tests M)) (hmW : ∀ f ∈ W, ∀ b, multiply e b f ∈ W)
    (hzW : ∀ f ∈ W, ∀ z ∈ Subgroup.center (rationalPoints M.G), GroupAction.leftTests z f ∈ W)
    (hsep : ∀ x ∈ traceSpan.{u} M e, (∀ f ∈ W, x f = 0) → x ∈ proper.{u} M)
    (p : Γ → ℂ) (hp : p ∈ Submodule.span ℂ (Set.range fun s : RealTorus Γ => fun z => phase z s))
    (hp0 : p 0 = 1) (hperiod : ∀ t, p t ≠ 0 → ∃ z ∈ Subgroup.center (rationalPoints M.G),
      e ((Weighted.twistedHeight M.α).height z) = t ∧
      ∀ i f, (τ i).trace (GroupAction.leftTests z f) = (τ i).trace f)
    (y : Γ) (x : Dist M) (hmem : x ∈ Submodule.span ℂ (Set.range fun i => (τ i).trace))
    (hz : ∀ f ∈ W, x (sliceAt e y f) = 0) :
    phaseCoefficients Γ (polynomial e a x) y = 0 := by
  have hxp := span_polynomial e τ a hpoly x hmem
  have hxt := span_modulation e τ x hmem
  have hw := span_vanish e τ W hzW p hperiod y x hmem hz
  have hh := weighted_polynomial_zero e a ha W hmW hsep _ (weight_mem e x y hxt hp) hw
  have he := weight_coefficient e hΓ y a x hxp hp
  rw [hh, map_zero, hp0, one_mul] at he
  exact he.symm

private theorem one_height (hΓ : FullLattice Γ)
    (a : Dist M →ₗ[ℂ] ℂ) (ha : ∀ x ∈ proper.{u} M, a x = 0)
    (hpoly : ∀ i, polynomial e a (τ i).trace ∈ phaseSpan Γ)
    (W : Submodule ℂ (Tests M)) (hmW : ∀ f ∈ W, ∀ b, multiply e b f ∈ W)
    (hzW : ∀ f ∈ W, ∀ z ∈ Subgroup.center (rationalPoints M.G), GroupAction.leftTests z f ∈ W)
    (hsep : ∀ x ∈ traceSpan.{u} M e, (∀ f ∈ W, x f = 0) → x ∈ proper.{u} M)
    (p : Γ → ℂ) (hp : p ∈ Submodule.span ℂ (Set.range fun s : RealTorus Γ => fun z => phase z s))
    (hp0 : p 0 = 1) (hperiod : ∀ t, p t ≠ 0 → ∃ z ∈ Subgroup.center (rationalPoints M.G),
      e ((Weighted.twistedHeight M.α).height z) = t ∧
      ∀ i f, (τ i).trace (GroupAction.leftTests z f) = (τ i).trace f)
    (y : Γ) : ∃ f ∈ W, ∀ i, (τ i).trace (sliceAt e y f) =
      phaseCoefficients Γ (polynomial e a (τ i).trace) y := by
  let c : Module.Dual ℂ (Dist M) := (Finsupp.lapply y).comp
    ((phaseCoefficients Γ).comp (polynomial e a))
  have hc := interpolate_on_subspace (V := Tests M) (U := ↥W) (fun i => (τ i).trace) c
    ((sliceAt e y).comp W.subtype)
  have hzero : ∀ x ∈ Submodule.span ℂ (Set.range fun i => (τ i).trace),
      (∀ f : W, x (sliceAt e y f.val) = 0) → c x = 0 := by
    intro x hx hz
    exact coefficient_zero e τ hΓ a ha hpoly W hmW hzW hsep p hp hp0 hperiod y x hx
      (fun f hf => hz ⟨f,hf⟩)
  obtain ⟨f, hf⟩ := hc hzero
  exact ⟨f.val, f.property, hf⟩

private theorem expand_coefficients (hΓ : FullLattice Γ) (q : RealTorus Γ → ℂ)
    (hq : q ∈ phaseSpan Γ) (A : Finset Γ) (hs : (phaseCoefficients Γ q).support ⊆ A)
    (s : RealTorus Γ) : (∑ y ∈ A, phase y s * phaseCoefficients Γ q y) = q s := by
  have he := congrFun (reconstruct hΓ hq) s
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp),
    Finset.sum_apply] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro y _
  exact mul_comm _ _

private theorem eval_slice (x : Dist M) (s : RealTorus Γ) (y : Γ) (f : Tests M) :
    modulation e s x (sliceAt e y f) = phase y s * x (sliceAt e y f) := by
  rw [modulation_apply, ← smul_eq_mul, ← map_smul]
  apply congrArg x
  apply Subtype.ext
  funext g
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (D.height g) s * ((if D.height g = y then 1 else 0) * f g) =
    phase y s * ((if D.height g = y then 1 else 0) * f g)
  by_cases h : D.height g = y <;> simp [h]

private theorem assemble_slices (hΓ : FullLattice Γ)
    (a : Dist M →ₗ[ℂ] ℂ) (hpoly : ∀ i, polynomial e a (τ i).trace ∈ phaseSpan Γ)
    (W : Submodule ℂ (Tests M)) (hmW : ∀ f ∈ W, ∀ b, multiply e b f ∈ W)
    (hslice : ∀ y : Γ, ∃ f ∈ W, ∀ i, (τ i).trace (sliceAt e y f) =
      phaseCoefficients Γ (polynomial e a (τ i).trace) y) :
    ∃ f ∈ W, ∀ i s, (τ i).traceAt e s f = a ((τ i).traceAt e s) := by
  choose g hg hmatch using hslice
  let U := fun i => (phaseCoefficients Γ (polynomial e a (τ i).trace)).support
  let A := Finset.univ.biUnion U
  refine ⟨∑ y ∈ A, sliceAt e y (g y), Submodule.sum_mem _ (fun y _ =>
    hmW _ (hg y) (fun t => if t = y then 1 else 0)), ?_⟩
  intro i s
  have hi : U i ⊆ A := fun y hy => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩
  rw [← mod_trace, map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (expand_coefficients hΓ _ (hpoly i) A hi s)
  intro y _
  rw [eval_slice, hmatch y i]

private theorem match_sum (a : Dist M →ₗ[ℂ] ℂ) (f : Tests M)
    (ha : ∀ x ∈ proper.{u} M, a x = 0) (hf : Kills f (proper.{u} M))
    (h : ∀ i s, (τ i).traceAt e s f = a ((τ i).traceAt e s))
    (x : Dist M) (hx : x ∈ proper.{u} M + Submodule.span ℂ
      (Set.range fun q : Fin k × RealTorus Γ => (τ q.1).traceAt e q.2)) : x f = a x := by
  obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.add_apply, map_add, ha b hb, hf b hb, zero_add, zero_add]
  clear hx
  induction hd using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨i,s⟩, rfl⟩ := hx; exact h i s
  | zero => rw [map_zero]; rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply, map_add, hx, hy]
  | smul c x _ hx => rw [LinearMap.smul_apply, map_smul, hx]

/-- A residual form vanishing on proper induction can be realized at each
visible level by a single test annihilating proper induction. -/
theorem interpolate [CharZero F] (hid : IdentityInductionStatement.{u})
    (hsep : CuspidalSeparationStatement.{u}) (hfin : EllipticFinitenessStatement.{u})
    (hM : AdmissibleCharacter M) (K : Level M) (a : Dist M →ₗ[ℂ] ℂ)
    (ha : ∀ x ∈ proper.{u} M, a x = 0) (hgood : Good.{u} M a) :
    ∃ f : Tests M, Kills f (proper.{u} M) ∧ ∀ x ∈ visible.{u} M K, x f = a x := by
  obtain ⟨hΓ, ⟨e⟩⟩ := (hasLatticeCoordinates M).2.2
  obtain ⟨W, hW, hmW, hzW, hs⟩ := hsep M hM e hΓ
  obtain ⟨k, τ, hirr, hspan, p, hp, hp0, hperiod⟩ := hfin M hM K e hΓ
  have hpoly (i) : polynomial e a (τ i).trace ∈ phaseSpan _ := by
    have he : polynomial e a (τ i).trace = fun s => a ((τ i).traceAt e s) := by
      funext s
      rw [polynomial_apply, mod_trace]
    rw [he]
    exact hid M hM a hgood e hΓ (τ i) (hirr i)
  obtain ⟨f, hf, hmatch⟩ := assemble_slices e τ hΓ a hpoly W hmW
    (one_height e τ hΓ a ha hpoly W hmW hzW hs p hp hp0 hperiod)
  exact ⟨f, hW f hf, fun x hx => match_sum e τ a f ha (hW f hf) hmatch x (hspan hx)⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
