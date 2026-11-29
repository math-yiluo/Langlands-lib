import Langlands.LinearAlgebra.GMFamilyCentralSlice
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetTerms

/-! # Change of variables at fixed central parameter

The integral (18) of Lapid 2011, §8, p.328 pairs spectral parameters with equal central
coordinates. At fixed first parameter `x`, write the difference using the Riesz map and a
linear identification of the two coordinate spaces. The second parameter runs over an affine
slice. Its image under the difference map is the whole relative space. The slice map carries
the supplied measure on the second relative coordinates to a constant multiple of relative
Euclidean volume, and `gramVolume_mul_eq_of_map` computes that constant. -/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace Langlands.GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {n : ℕ}

/-- Change the second coordinate from the difference of spectral parameters to the second
parameter. The first coordinate is retained. -/
def spectralPairEquiv (Ψ : (Fin n → ℝ) ≃ₗ[ℝ] a)
    (B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    ((Fin n → ℝ) × StrongDual ℝ a) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun p := (p.1, B (p.1 - Ψ.symm ((InnerProductSpace.toDual ℝ a).symm p.2)))
  invFun p := (p.1, InnerProductSpace.toDual ℝ a (Ψ (p.1 - B.symm p.2)))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_sub_add_comm]
  map_smul' r p := by simp [smul_sub]

@[simp] theorem spectralPairEquiv_apply (Ψ : (Fin n → ℝ) ≃ₗ[ℝ] a)
    (B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) (Λ : StrongDual ℝ a) :
    spectralPairEquiv Ψ B (x, Λ) = (x, B (x - Ψ.symm ((InnerProductSpace.toDual ℝ a).symm Λ))) :=
  rfl

@[simp] theorem spectralPairEquiv_symm_apply (Ψ : (Fin n → ℝ) ≃ₗ[ℝ] a)
    (B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (x x' : Fin n → ℝ) :
    (spectralPairEquiv Ψ B).symm (x, x') = (x, InnerProductSpace.toDual ℝ a (Ψ (x - B.symm x'))) :=
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- The measure of the spectral difference at fixed centre. The map `A` carries `ν × dz` to
Lebesgue measure on the supplied spectral coordinates of the second parameter, so `ν` is a
positive multiple `c · du` of Lebesgue measure. The slice map `f` is affine with linear part
`-L`, where `L u = Ψ (B⁻¹ (A (u, 0)))`, and it pushes `ν` to `c / gram(L e_i)` times relative
Euclidean volume. After multiplication by the spectral and
central Gram volumes this factor becomes `|det B|`, where `B` compares the transported
coordinates with the supplied ones. -/
theorem exists_fixedCentralSlice {R : Finset E} {r m : ℕ}
    (Ψ : (Fin n → ℝ) ≃ₗ[ℝ] a) (B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (A : ((Fin r → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ))
    {ν : Measure (Fin r → ℝ)}
    (hA : MeasurePreserving A (ν.prod (volume : Measure (Fin m → ℝ))) volume)
    (z : Fin m → E) (hz : Submodule.span ℝ (Set.range z) = centralSpace R)
    (hza : centralSpace R ≤ a) (hm : Module.finrank ℝ (centralSpace R) = m)
    (hpair : ∀ u v s, ⟪(Ψ (B.symm (A (u, v))) : E), z s⟫ = v s)
    (x : Fin n → ℝ) (v : Fin m → ℝ) (hx : ∀ s, ⟪(Ψ x : E), z s⟫ = v s) :
    let K := gramVolume (fun k => Ψ (Pi.single k 1)) * gramVolume z
    let δ := |LinearMap.det (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|
    ∃ f : (Fin r → ℝ) → relativeSpace R a, MeasurableEmbedding f ∧
      (∀ u, dualParam R a (f u) = InnerProductSpace.toDual ℝ a (Ψ (x - B.symm (A (u, v))))) ∧
      ∀ g : relativeSpace R a → ℂ, Integrable g → Integrable (g ∘ f) ν ∧
        (∫ u, (K : ℂ) * g (f u) ∂ν) = (δ : ℂ) * ∫ y, g y := by
  classical
  let U := relativeSpace R a
  let N := A.trans B.symm
  let δ := |LinearMap.det (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|
  have hδ : 0 < δ := abs_pos.mpr (LinearEquiv.isUnit_det' B).ne_zero
  obtain ⟨c, hc, hν⟩ := exists_eq_smul_volume_of_measurePreserving A hA
  have hr : Module.finrank ℝ U = r := by
    have ha : Module.finrank ℝ a = n := by
      simpa only [Module.finrank_fin_fun] using Ψ.finrank_eq.symm
    have hn : r + m = n := by
      simpa only [Module.finrank_prod, Module.finrank_fin_fun] using A.finrank_eq
    have h := Submodule.finrank_add_inf_finrank_orthogonal hza
    rw [hm, ha, inf_comm] at h
    change m + Module.finrank ℝ U = n at h
    omega
  have hU (w : a) (hw : ∀ s, ⟪(w : E), z s⟫ = 0) : (w : E) ∈ U := by
    refine ⟨w.2, ?_⟩
    change (w : E) ∈ (centralSpace R)ᗮ
    rw [← hz, Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      rw [real_inner_comm, hw]
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul s y _ h => rw [real_inner_smul_left, h, mul_zero]
  have hLmem (u : Fin r → ℝ) : (Ψ (N (u, 0)) : E) ∈ U := hU _ fun s => hpair u 0 s
  let L₀ : (Fin r → ℝ) →ₗ[ℝ] E := a.subtype ∘ₗ Ψ.toLinearMap ∘ₗ N.toLinearMap ∘ₗ
    LinearMap.inl ℝ (Fin r → ℝ) (Fin m → ℝ)
  let L : (Fin r → ℝ) →ₗ[ℝ] U := L₀.codRestrict U hLmem
  have hL : Function.Injective L := by
    intro u u' h
    have he := congrArg (fun w : U => (w : E)) h
    change (Ψ (N (u, 0)) : E) = (Ψ (N (u', 0)) : E) at he
    exact congrArg Prod.fst (N.injective (Ψ.injective (Subtype.ext he)))
  have hLb : Function.Bijective L := by
    refine ⟨hL, ?_⟩
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hr])]
    exact hL
  let y₀ : U := ⟨(Ψ (x - N (0, v)) : E), hU _ fun s => by
    have hv := hpair 0 v s
    change ⟪(Ψ (N (0, v)) : E), z s⟫ = v s at hv
    rw [map_sub, Submodule.coe_sub, inner_sub_left, hx, hv, sub_self]⟩
  let Φ := (LinearEquiv.ofBijective L hLb).trans (LinearEquiv.neg ℝ : U ≃ₗ[ℝ] U)
  let f : (Fin r → ℝ) → U := fun u => y₀ + Φ u
  have hf (u : Fin r → ℝ) : f u = y₀ - L u := by
    change y₀ + (-L u) = y₀ - L u
    rw [sub_eq_add_neg]
  have hfe : MeasurableEmbedding f :=
    (Φ.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft y₀)).measurableEmbedding
  have hdiff (u : Fin r → ℝ) : dualParam R a (f u) =
      InnerProductSpace.toDual ℝ a (Ψ (x - B.symm (A (u, v)))) := by
    apply congrArg (InnerProductSpace.toDual ℝ a)
    apply Subtype.ext
    have huv : (u, v) = (0, v) + (u, 0) := by simp
    change ((f u : U) : E) = (Ψ (x - N (u, v)) : E)
    rw [hf]
    change (Ψ (x - N (0, v)) : E) - (Ψ (N (u, 0)) : E) = _
    rw [huv, map_add, ← Submodule.coe_sub, ← map_sub, sub_sub]
  have hN : Measure.map N (ν.prod (volume : Measure (Fin m → ℝ))) =
      ENNReal.ofReal δ • (volume : Measure (Fin n → ℝ)) := by
    have hmeas : Measurable (B.symm : (Fin n → ℝ) → (Fin n → ℝ)) :=
      B.symm.toContinuousLinearEquiv.continuous.measurable
    change Measure.map (B.symm ∘ A) _ = _
    rw [← Measure.map_map hmeas hA.measurable, hA.map_eq]
    change Measure.map B.symm.toLinearMap volume = _
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (LinearEquiv.isUnit_det' B.symm).ne_zero,
      LinearEquiv.det_coe_symm, inv_inv]
  have hzU (s : Fin m) : z s ∈ Uᗮ ⊓ a := by
    have hzs : z s ∈ centralSpace R := by
      rw [← hz]
      exact Submodule.subset_span (Set.mem_range_self s)
    exact ⟨Submodule.orthogonal_le (show U ≤ (centralSpace R)ᗮ from inf_le_right)
      (Submodule.le_orthogonal_orthogonal _ hzs), hza hzs⟩
  have hK := gramVolume_mul_eq_of_map a U inf_le_left hr Ψ N hc hν hδ hN hLmem z hzU
    (fun k s => by
      have h := hpair 0 (Pi.single k 1) s
      change ⟪(Ψ (N (0, Pi.single k 1)) : E), z s⟫ =
        (Pi.single k (1 : ℝ) : Fin m → ℝ) s at h
      simpa only [Pi.single_apply, eq_comm] using h)
  rw [gramVolume_subtype a (fun k => Ψ (Pi.single k 1))] at hK
  change c * gramVolume (fun k => Ψ (Pi.single k 1)) * gramVolume z =
    δ * gramVolume (fun k => (L (Pi.single k 1) : E)) at hK
  have hgramE : 0 < gramVolume (fun k => (L (Pi.single k 1) : E)) := by
    rw [gramVolume_subtype U (fun k => L (Pi.single k 1))]
    let b := (Pi.basisFun ℝ (Fin r)).map (LinearEquiv.ofBijective L hLb)
    have hb (k : Fin r) : b k = L (Pi.single k 1) := by simp [b]
    rw [show (fun k => L (Pi.single k 1)) = (b : Fin r → U) from funext fun k => (hb k).symm]
    exact (gramVolume_pos_iff _).mpr b.linearIndependent
  refine ⟨f, hfe, hdiff, fun g hg => ⟨?_, ?_⟩⟩
  · refine hfe.integrable_map_iff.mp ?_
    have hmap : Measure.map f ν =
        ENNReal.ofReal c • (ENNReal.ofReal (gramVolume (fun i => Φ (Pi.single i 1)))⁻¹ •
          (volume : Measure U)) := by
      change Measure.map ((y₀ + ·) ∘ Φ) ν = _
      have hΦ : Measurable (Φ : (Fin r → ℝ) → U) :=
        Φ.toContinuousLinearEquiv.continuous.measurable
      have hy : Measurable (fun y : U => y₀ + y) := by fun_prop
      rw [← Measure.map_map hy hΦ, hν, Measure.map_smul _ hΦ.aemeasurable,
        map_volume_linearEquiv Φ, Measure.map_smul _ hy.aemeasurable,
        Measure.map_smul _ hy.aemeasurable,
        map_add_left_eq_self]
    rw [hmap]
    exact (hg.smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_const_mul, hν, show (fun u => g (f u)) = fun u => g (y₀ - L u) by simp [hf],
      integral_sub_linearMap U L hL hr hc.le, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [← mul_assoc, mul_comm (gramVolume (fun k => Ψ (Pi.single k 1)) * gramVolume z) c,
      ← mul_assoc, hK, mul_assoc, mul_inv_cancel₀ hgramE.ne', mul_one]

end Langlands.GMFamily
