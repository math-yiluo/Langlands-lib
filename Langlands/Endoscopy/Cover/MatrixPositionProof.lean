import Langlands.Endoscopy.Cover.MatrixPosition

/-! # The ordinary parameter of the two Weil matrices -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover
open TransferFactor Data Parameter Langlands.GroupTheory

universe u

section
variable {Γ W Y : Type u} [Group Γ] [TopologicalSpace Γ] [Group W] [TopologicalSpace W]
  [AddCommGroup Y] {ρ : Representation ℤ Γ Y} {q : W →ₜ* Γ} {tr tx : TwoCocycle ρ}

private theorem cancelMatrixLabels {A : Type*} [CommGroup A] (a b c d e f s t : A) :
    a * b * (s / t) * (c * d * t) / (e * f * s) = a * c / e * (b * d / f) := by
  rw [mul_mul_mul_comm (a * b), div_mul_cancel, mul_div_mul_right_eq_div,
    mul_mul_mul_comm a, mul_div_mul_comm]

private def matrixOrdinary (r : ParameterCochain tr q) (u₁ : ParameterCochain tx q)
    (k : ParameterCochain (tr / tx) q) : ordinaryCocycles ρ q :=
  ⟨k.val * u₁.val / r.val, by
    intro a b
    simp only [ContinuousMap.div_apply, ContinuousMap.mul_apply, k.property, u₁.property,
      r.property, smul_div', smul_mul']
    exact cancelMatrixLabels _ _ _ _ _ _ (lCocycle tr (q a, q b)) (lCocycle tx (q a, q b))⟩

private theorem remove_twists {A : Type*} [CommGroup A] (r c u : A) :
    r * c * u⁻¹ * u / r = c := by
  rw [inv_mul_cancel_right, mul_comm, mul_div_cancel_right]

private theorem move_boundary {A : Type*} [CommGroup A] (b k d u r : A) :
    b * k * d * u / r = b * (k * u / r) * d := by
  rw [mul_right_comm (b * k), mul_assoc b k, mul_div_right_comm, mul_div_assoc]

end

set_option maxHeartbeats 1600000 in
theorem matrixPosition : MatrixPositionStatement := by
  intro matrices sections rel ev W _ _ _ L a D Γ _ _ X Y _ _ ι ιH _ _ P b PH bH σ ρ q χ j x xH
    s₀ sH c hc
  obtain ⟨ds, dsH, cG, cH, hg, hh, hc⟩ := hc
  obtain ⟨eG, eH, compare⟩ := matrices D P b PH bH σ ρ q.toMonoidHom χ j x xH s₀ sH cG cH c
    ds dsH hg hh hc
  refine ⟨cG, cH, hc, eG, eH, ?_⟩
  intro rG mG rH mH coordG coordH tr tx tG tH ht r u₀ hr J hJ hJ' g h p hg' hh' hg₀ hh₀
  have cent : ∀ y, p y = 1 → (∀ z, y * J z = J z * y) → y ∈ J.range := by
    intro y hy hyJ
    change y.val.2 = 1 at hy
    have mem : (y.val.1, (1 : W)) ∈ L.group := by rw [← hy]; exact y.property
    have comm (t) : y.val.1 * j t = j t * y.val.1 := by
      obtain ⟨z, rfl⟩ := (AnalyticDual.character ρ).surjective t
      have eq := congrArg (fun y : L.group => y.val.1) (hyJ z)
      change y.val.1 * (J z).val.1 = (J z).val.1 * y.val.1 at eq
      rw [hJ'] at eq
      exact eq
    obtain ⟨t, ht'⟩ := ds.centralizer_le y.val.1 mem comm
    obtain ⟨z, rfl⟩ := (AnalyticDual.character ρ).surjective t
    exact ⟨z, Subtype.ext ((hJ' z).trans (Prod.ext ht' hy.symm))⟩
  obtain ⟨_, ratios, atOne⟩ := sections rel ev ρ q p J hJ cent tG tH tr tx ht g h hg' hh'
  obtain ⟨k, hk⟩ := (ratios 1 1).exists
  obtain ⟨_, boundary, unique⟩ := atOne k hk
  refine ⟨ratios, matrixOrdinary r u₀ k, ?_, ?_, ?_⟩
  · let r₁ := fun w => (AnalyticDual.character ρ (u₀.val w))⁻¹
    obtain ⟨hsec, hratio, _⟩ := compare rG mG rH mH coordG coordH r₁
    intro w
    have eq := hk w
    rw [map_one, one_mul, inv_one, mul_one, one_mul, mul_one] at eq
    have eq' := congrArg (fun y : L.group => y.val.1) eq
    change coveredSection h w = (J (k.val w)).val.1 * coveredSection g w at eq'
    rw [hJ', hg₀, hh₀] at eq'
    have hval : AnalyticDual.character ρ (k.val w) = rG w / rH w * c w * r₁ w := by
      have hw := hsec w
      rw [hratio] at hw
      exact ds.injective (mul_right_cancel (eq'.symm.trans hw))
    change AnalyticDual.character ρ (k.val w * u₀.val w / r.val w) = c w
    rw [map_div, map_mul, hval, hr]
    exact remove_twists _ _ (AnalyticDual.character ρ (u₀.val w))
  · intro d e k' hk' w
    rw [boundary d e k' hk' w]
    exact move_boundary _ _ _ _ _
  · intro S _ _ M hM hd hcov x y hx hy
    exact unique M hM hd hcov 2 x y hx hy

end Langlands.Endoscopy.Cover
