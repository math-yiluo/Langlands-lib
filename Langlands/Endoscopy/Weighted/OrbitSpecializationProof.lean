import Langlands.Endoscopy.Weighted.OrbitSpecialization
import Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof

/-! # Specializing two normalized orbit vectors at a common point -/

open Classical Filter Topology
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm TorusCancellation

universe t

/-- An inequality between continuous functions on a dense set near a point
holds on a neighborhood of the point. -/
private theorem eventually_le_of_dense {X : Type*} [TopologicalSpace X] {T : Set X} (hT : Dense T)
    {x : X} {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ᶠ b in 𝓝[T] x, φ b ≤ ψ b) : ∀ᶠ b in 𝓝 x, φ b ≤ ψ b := by
  filter_upwards [eventually_nhds_nhdsWithin.mpr h] with y hy
  have : NeBot (𝓝[T] y) := mem_closure_iff_nhdsWithin_neBot.mp (hT y)
  exact le_of_tendsto_of_tendsto ((hφ.tendsto y).mono_left nhdsWithin_le_nhds)
    ((hψ.tendsto y).mono_left nhdsWithin_le_nhds) hy

/-- Remove the indexed walls while retaining a vector identity for all orbit points.
The vector `w` here already incorporates the common factor. -/
private theorem cancelVector {F : Type t} [NontriviallyNormedField F]
    {I ι κ J : Type} [Fintype I] [Fintype ι] [Fintype κ] {D : ℕ} {α : J → I → ℤ}
    (hα : ∀ j, Primitive (α j)) {T : Set (Torus F I)} (hT : Dense T)
    {w : Torus F I → (ι → F) → κ → F} {U : Set (ι → F)} (hU : IsOpen U) (hne : U.Nonempty)
    (hB : ∀ x ∈ U, ∃ B : ℝ, ∀ᶠ b in 𝓝[T] 1, ‖w b x‖ ≤ B) (s : Finset J) :
    (∀ b ∈ T, ∀ j ∈ s, wall (α j) b ≠ 0) →
    ∀ f : κ → Torus F I → (ι → F) → F, (∀ k, f k ∈ space F I ι D) →
      (∀ᶠ b in 𝓝[T] 1, ∀ x k, f k b x = (∏ j ∈ s, wall (α j) b) * w b x k) →
      ∃ g : κ → Torus F I → (ι → F) → F, (∀ k, g k ∈ space F I ι D) ∧
        ∀ᶠ b in 𝓝[T] 1, ∀ x k, g k b x = w b x k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ f hf hfW
    refine ⟨f, hf, ?_⟩
    simpa only [Finset.prod_empty, one_mul] using hfW
  | insert j s hj ih =>
    intro hsT f hf hfW
    have hvan : ∀ k, ∀ x ∈ U, ∀ᶠ b in 𝓝 (1 : Torus F I), eval (α j) b = 1 → f k b x = 0 := by
      intro k x hx
      obtain ⟨B, hBx⟩ := hB x hx
      have hle : ∀ᶠ b in 𝓝[T] (1 : Torus F I),
          ‖f k b x‖ ≤ ‖∏ i ∈ insert j s, wall (α i) b‖ * B := by
        filter_upwards [hfW, hBx] with b hb hBb
        rw [hb x k, norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (w b x) k).trans hBb) (norm_nonneg _)
      have hle' := eventually_le_of_dense (φ := fun b => ‖f k b x‖)
        (ψ := fun b => ‖∏ i ∈ insert j s, wall (α i) b‖ * B) hT
        (space_continuous (hf k) x).norm
        ((continuous_finsetProd _ fun i _ => continuous_wall (α i)).norm.mul continuous_const)
        hle
      filter_upwards [hle'] with b hb hαb
      have hw : wall (α j) b = 0 := by simp [wall, hαb]
      rw [Finset.prod_insert hj, hw, zero_mul, norm_zero, zero_mul] at hb
      exact norm_le_zero_iff.mp hb
    choose g hg hfg using fun k =>
      wallDivision F I ι D (α j) (hα j) U hU hne (f k) (hf k) (hvan k)
    refine ih (fun b hb i hi => hsT b hb i (Finset.mem_insert_of_mem hi)) g hg ?_
    filter_upwards [hfW, eventually_mem_nhdsWithin] with b hb hbT x k
    apply mul_left_cancel₀ (hsT b hbT j (Finset.mem_insert_self j s))
    rw [← hfg k b x, hb x k, Finset.prod_insert hj, mul_assoc]

variable {F : Type t} [NontriviallyNormedField F]
  {I ι κ : Type} [Fintype I] [Fintype ι] [Fintype κ] {D : ℕ}
  {T : Set (Torus F I)} {u : Torus F I → F} {w : Torus F I → (ι → F) → κ → F}

/-- Absorb the continuous factor, cancel the walls and use the lower bound
at the original witness to obtain a nonzero coordinate. -/
private theorem specializeVector (hT : Dense T) (hw : WallNumerator D T u w) (h : OrbitBounds T w) :
    ∃ g : κ → Torus F I → (ι → F) → F, (∀ k, g k ∈ space F I ι D) ∧
      (∀ᶠ b in 𝓝[T] 1, ∀ x k, g k b x = u b * w b x k) ∧ ∃ x k, g k 1 x ≠ 0 := by
  obtain ⟨hu, hu1, N, β, f, hβ, hTw, hf, hfW⟩ := hw
  obtain ⟨U, hU, hB, x₀, hx₀, c, hc, hcW⟩ := h
  have hTw' : ∀ b ∈ T, ∀ j ∈ (Finset.univ : Finset (Fin N)), wall (β j) b ≠ 0 := by
    intro b hb j hj
    exact Finset.prod_ne_zero_iff.mp (hTw b hb) j hj
  have hB' : ∀ x ∈ U, ∃ B : ℝ, ∀ᶠ b in 𝓝[T] 1, ‖u b • w b x‖ ≤ B := by
    intro x hx
    obtain ⟨B, hBx⟩ := hB x hx
    refine ⟨(‖u 1‖ + 1) * B, ?_⟩
    have hbound : ∀ᶠ b in 𝓝[T] 1, ‖u b‖ ≤ ‖u 1‖ + 1 :=
      (hu.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually_le_const (lt_add_one _)
    filter_upwards [hbound, hBx] with b hub hbx
    rw [norm_smul]
    exact mul_le_mul hub hbx (norm_nonneg _) (by positivity)
  have hfW' : ∀ᶠ b in 𝓝[T] 1, ∀ x k, f k b x = walls β b * (u b • w b x) k := by
    filter_upwards [hfW] with b hb x k
    rw [hb x k, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]
  obtain ⟨g, hg, hgW⟩ := cancelVector (w := fun b x => u b • w b x) hβ hT hU ⟨x₀, hx₀⟩ hB'
    Finset.univ hTw' f hf hfW'
  refine ⟨g, hg, hgW, x₀, ?_⟩
  have hcont : Continuous fun b => ‖fun k => g k b x₀‖ :=
    (continuous_pi fun k => space_continuous (hg k) x₀).norm
  have : NeBot (𝓝[T] (1 : Torus F I)) := mem_closure_iff_nhdsWithin_neBot.mp (hT 1)
  have hle : ‖u 1‖ * c ≤ ‖fun k => g k 1 x₀‖ := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[T] (1 : Torus F I))
      ((hu.norm.tendsto.mono_left nhdsWithin_le_nhds).mul_const c)
      ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hcW, hgW] with b h₁ h₂
    rw [show (fun k => g k b x₀) = u b • w b x₀ from funext (h₂ x₀), norm_smul]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  by_contra! h0
  rw [show (fun k => g k 1 x₀) = 0 from funext h0, norm_zero] at hle
  exact (mul_pos (norm_pos_iff.mpr hu1) hc).not_ge hle

omit [Fintype ι] [Fintype κ] in
private theorem scaleNumerator {J : Type} [Fintype J] (α : J → I → ℤ) (m d : J → ℕ)
    (hw : WallNumerator D T u w) :
    WallNumerator D T u (fun b x => rootOrderProduct α m d b • w b x) := by
  have hmul : Multiplies F I ι D (rootOrderProduct α m d) := by
    unfold rootOrderProduct
    simpa only [torusEval_zsmul, zpow_natCast, Units.val_pow_eq_pow_val] using
      (multiplies_factor (F := F) (ι := ι) (D := D) (fun j => (m j : ℤ) • α j) d)
  obtain ⟨hu, hu1, N, β, f, hβ, hTw, hf, hfW⟩ := hw
  refine ⟨hu, hu1, N, β, fun k b x => rootOrderProduct α m d b * f k b x,
    hβ, hTw, fun k => hmul _ (hf k), ?_⟩
  filter_upwards [hfW] with b hb x k
  rw [hb x k, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Both normalizations specialize at a common orbit point even when their
bounds are given on different open sets. -/
theorem orbitSpecialization : OrbitSpecializationStatement.{t} := by
  intro F _ _ I ι κ _ _ _ D T u w hT hw
  refine ⟨specializeVector hT hw, ?_⟩
  intro J K _ _ α m d q n e h₁ h₂
  obtain ⟨f, hf, hfw, x₁, k, hfk⟩ := specializeVector hT (scaleNumerator α m d hw) h₁
  obtain ⟨g, hg, hgw, x₂, l, hgl⟩ := specializeVector hT (scaleNumerator (α ∘ q) n e hw) h₂
  obtain ⟨P, hP⟩ := space_exists_polynomial (hf k) 1
  obtain ⟨Q, hQ⟩ := space_exists_polynomial (hg l) 1
  have hp : P ≠ 0 := fun h => hfk (by rw [hP, h, map_zero])
  have hq : Q ≠ 0 := fun h => hgl (by rw [hQ, h, map_zero])
  have hex : ∃ x, MvPolynomial.eval x (P * Q) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hp hq (MvPolynomial.funext fun x => by rw [h x, map_zero])
  obtain ⟨x, hx⟩ := hex
  rw [map_mul, ← hP x, ← hQ x] at hx
  refine ⟨κ, T, fun b => u b • w b x, fun b k => f k b x, fun b l => g l b x, hT,
    continuous_pi (fun j => space_continuous (hf j) x),
    continuous_pi (fun j => space_continuous (hg j) x), ?_, ?_, ?_⟩
  · intro h
    exact hx (mul_eq_zero.mpr (.inl (congrFun h k)))
  · intro h
    exact hx (mul_eq_zero.mpr (.inr (congrFun h l)))
  · filter_upwards [hfw, hgw] with b hb hb'
    exact ⟨(funext (hb x)).trans (smul_comm (u b) _ (w b x)),
      (funext (hb' x)).trans (smul_comm (u b) _ (w b x))⟩

end Langlands.Endoscopy.Weighted.Unramified
