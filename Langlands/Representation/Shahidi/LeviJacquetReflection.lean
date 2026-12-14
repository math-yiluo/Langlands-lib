import Langlands.Representation.Shahidi.BlockReflection
import Langlands.Representation.RankinSelberg.Measures
import Langlands.HarmonicAnalysis.JacquetActionStableTransport

/-! # Reflection of the two Levi-stabilized Jacquet integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg
open scoped Pointwise

universe uF uV uW

section Transport

variable {X Y G H : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Group G] [TopologicalSpace G] [DistribMulAction G Y]
  [Group H] [TopologicalSpace H] [DistribMulAction H X]
  {μ : Measure X} {f : Y → ℂ} {z : ℂ}

/-- Transport the two stabilization thresholds across different additive spaces. -/
private theorem pullbackStable (e : X ≃+ Y) (he : Continuous e)
    (hei : Continuous e.symm) (θ : H ≃ₜ* G)
    (hEquiv : ∀ γ : H, ∀ x : X, e (γ • x) = θ γ • e x)
    (h : HasActionStableIntegral G (μ.map e) f z) :
    HasActionStableIntegral H μ (f ∘ e) z := by
  let E : X ≃ₜ Y := ⟨e.toEquiv, he, hei⟩
  obtain ⟨Γ, hΓ, K, hK, hf⟩ := h
  refine ⟨Γ.comap θ.toMonoidHom θ.continuous, ?_, K.comap e.toAddMonoidHom he, ?_, ?_⟩
  · change IsCompact (θ ⁻¹' (Γ : Set G))
    have hpre : θ.symm '' (Γ : Set G) = θ ⁻¹' (Γ : Set G) :=
      θ.toEquiv.image_symm_eq_preimage _
    rw [← hpre]
    exact hΓ.image θ.symm.continuous
  · change IsCompact (e ⁻¹' (K : Set Y))
    have hpre : e.symm '' (K : Set Y) = e ⁻¹' (K : Set Y) := e.toEquiv.image_symm_eq_preimage _
    rw [← hpre]
    exact hK.image hei
  · intro L hL hKL hnorm
    let L' := L.comap e.symm.toAddMonoidHom hei
    have hL' : (L' : Set Y) = e '' (L : Set X) := (e.toEquiv.image_eq_preimage_symm _).symm
    have hKL' : K ≤ L' := by
      intro x hx
      exact hKL (show e.symm x ∈ K.comap e.toAddMonoidHom he by simpa using hx)
    have hnorm' : ∀ γ ∈ Γ, γ • (L' : Set Y) ⊆ L' := by
      rintro γ hγ _ ⟨x, hx, rfl⟩
      have hθ : θ.symm γ ∈ Γ.comap θ.toMonoidHom θ.continuous := by
        change θ (θ.symm γ) ∈ Γ
        simpa using hγ
      have heθ := hEquiv (θ.symm γ) (e.symm x)
      rw [θ.apply_symm_apply, e.apply_symm_apply] at heθ
      change e.symm (γ • x) ∈ L
      rw [← heθ, e.symm_apply_apply]
      exact hnorm _ hθ (Set.smul_mem_smul_set hx)
    obtain ⟨hi, hv⟩ := hf L' (hL'.symm ▸ hL.image he) hKL' hnorm'
    have hp : E.toMeasurableEquiv ⁻¹' (L' : Set Y) = (L : Set X) := by
      change e ⁻¹' _ = _
      rw [hL', Set.preimage_image_eq _ e.injective]
    have hm : (μ.map e).restrict (L' : Set Y) =
        (μ.restrict (L : Set X)).map E.toMeasurableEquiv := by
      change (μ.map E.toMeasurableEquiv).restrict (L' : Set Y) = _
      rw [MeasurableEquiv.restrict_map, hp]
    rw [IntegrableOn, hm] at hi
    refine ⟨(integrable_map_equiv E.toMeasurableEquiv f).mp hi, ?_⟩
    rwa [hm, integral_map_equiv] at hv

end Transport

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] [T2Space F] [LocallyCompactSpace F]
  (μ : AdditiveHaarMeasure F) (m n : ℕ)

private local instance matrixBorel (r c : ℕ) : BorelSpace (Matrix (Fin r) (Fin c) F) :=
  inferInstanceAs (BorelSpace (Fin r → Fin c → F))

/-- Reflection on rectangular coordinates with its measurable inverse. -/
def radicalReflectionMeasurable : Matrix (Fin m) (Fin n) F ≃ᵐ Matrix (Fin n) (Fin m) F where
  toEquiv := (radicalReflection m n F).toEquiv
  measurable_toFun := (continuous_radicalReflection m n F).measurable
  measurable_invFun := (continuous_radicalReflection n m F).measurable

theorem measurePreserving_radicalReflection :
    MeasurePreserving (radicalReflection m n F) (rectangularMeasure μ m n) (rectangularMeasure μ n m) := by
  have hm := (continuous_radicalReflection m n F).measurable
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ : Fin n => Set.pi Set.univ '' Set.pi Set.univ
      fun _ : Fin m => {t : Set F | MeasurableSet t})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.measure.toFiniteSpanningSetsIn) ?_
  intro S hS
  choose t ht hSt using hS
  obtain rfl : S = fun j => Set.pi Set.univ (t j) := funext fun j => (hSt j).symm
  have hmeasS : MeasurableSet
      (Set.pi Set.univ (fun j => Set.pi Set.univ (t j)) : Set (Matrix (Fin n) (Fin m) F)) :=
    MeasurableSet.univ_pi fun j => MeasurableSet.univ_pi fun i => ht j i (Set.mem_univ i)
  have hpre : (radicalReflection m n F ⁻¹'
      (Set.pi Set.univ (fun j => Set.pi Set.univ (t j)) : Set (Matrix (Fin n) (Fin m) F))) =
      Set.pi Set.univ fun i : Fin m => Set.pi Set.univ fun j : Fin n => Neg.neg ⁻¹' t j.rev i.rev := by
    ext x
    constructor <;> intro hx i _ j _ <;> simpa only [Set.mem_preimage, radicalReflection_apply,
      Fin.rev_rev] using hx j.rev trivial i.rev trivial
  refine (Measure.map_apply hm hmeasS).trans ?_
  rw [hpre]
  change Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => μ.measure)) _ = _
  simp only [Measure.pi_pi]
  rw [Finset.prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  exact (Measure.measurePreserving_neg μ.measure).measure_preimage (ht j.rev i.rev trivial).nullMeasurableSet

private theorem pullbackRadical {f : Matrix (Fin n) (Fin m) F → ℂ} {z : ℂ}
    (h : HasActionStableIntegral (upperUnipotent n F × upperUnipotent m F) (rectangularMeasure μ n m) f z) :
    HasActionStableIntegral (upperUnipotent m F × upperUnipotent n F) (rectangularMeasure μ m n)
      (f ∘ radicalReflection m n F) z := by
  apply pullbackStable (radicalReflection m n F) (continuous_radicalReflection m n F)
    (continuous_radicalReflection n m F) (leviUnipotentReflection m n F) (radicalReflection_leviSmul m n F)
  rwa [(measurePreserving_radicalReflection μ m n).map_eq]

variable (ψ : UnitaryAdditiveCharacter F) {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ℓ : V →ₗ[ℂ] ℂ} {L : W →ₗ[ℂ] ℂ} {z : ℂ}
  {f : GeneralLinear (m + 1 + (n + 1)) F → V} {g : GeneralLinear (n + 1 + (m + 1)) F → W}

theorem hasLeviJacquetIntegral_of_reflection
    (hfg : ∀ x, L (g (blockReflection (m + 1) (n + 1) F x)) = ℓ (f x))
    (h : HasLeviJacquetIntegral n m (ψ.scale (-1)) L (rectangularMeasure μ (m + 1) (n + 1)) g z) :
    HasLeviJacquetIntegral m n ψ ℓ (rectangularMeasure μ (n + 1) (m + 1)) f z := by
  apply (pullbackRadical μ (n + 1) (m + 1) h).congr
  intro X
  rw [Function.comp_apply, jacquetIntegrand_apply, jacquetIntegrand_apply,
    ← blockReflection_blockWeyl m.succ n.succ, ← blockReflection_intertwiningUnipotent,
    ← map_mul, hfg, intertwiningJacquetKernel_eq_neg_corner, intertwiningJacquetKernel_eq_neg_corner]
  simp only [radicalReflection_apply, Fin.rev_zero, Fin.rev_last, neg_neg]
  congr 1
  change ψ.complex ((↑(-1 : Fˣ) : F) * _) = _
  simp

theorem hasLeviSwappedJacquetIntegral_of_reflection
    (hfg : ∀ x, L (g (blockReflection (m + 1) (n + 1) F x)) = ℓ (f x))
    (h : HasLeviSwappedJacquetIntegral n m (ψ.scale (-1)) L (rectangularMeasure μ (n + 1) (m + 1)) g z) :
    HasLeviSwappedJacquetIntegral m n ψ ℓ (rectangularMeasure μ (m + 1) (n + 1)) f z := by
  apply (pullbackRadical μ (m + 1) (n + 1) h).congr
  intro X
  rw [Function.comp_apply, swappedJacquetIntegrand_apply, swappedJacquetIntegrand_apply,
    ← blockReflection_blockWeyl m.succ n.succ, ← blockReflection_upper, ← map_inv,
    ← map_mul, hfg, upperJacquetKernel_eq_neg_corner, upperJacquetKernel_eq_neg_corner]
  simp only [radicalReflection_apply, Fin.rev_zero, Fin.rev_last, neg_neg]
  congr 1
  change ψ.complex ((↑(-1 : Fˣ) : F) * _) = _
  simp

end Langlands.Shahidi
