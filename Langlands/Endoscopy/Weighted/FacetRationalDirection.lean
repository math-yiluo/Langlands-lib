import Langlands.Endoscopy.Weighted.FacetChamberSigns

/-! # Integral pairings with the root signs of a point of the fixed apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard
open scoped RealInnerProductSpace

universe i x y r v

section Approximation

variable {X : Type*} [AddCommGroup X] [Module.Finite ℤ X]

/-- **Integral approximation of signs.** For a real-valued additive map `μ` on a finitely
generated abelian group and finitely many elements `s`, there is an integral additive map `w`
with the signs of `μ` on `s` (zero exactly where `μ` is zero) that is invariant under every
endomorphism fixing `μ`. -/
theorem exists_integral_signs (μ : X →ₗ[ℤ] ℝ) (s : Finset X) :
    ∃ w : X →ₗ[ℤ] ℤ, (∀ f : X →ₗ[ℤ] X, μ ∘ₗ f = μ → w ∘ₗ f = w) ∧
      ∀ χ ∈ s, (0 < w χ ↔ 0 < μ χ) ∧ (w χ = 0 ↔ μ χ = 0) := by
  classical
  let M := LinearMap.range μ
  let β := Module.finBasis ℤ M
  let m := Module.finrank ℤ M
  let lam : Fin m → X →ₗ[ℤ] ℤ := fun k => β.coord k ∘ₗ μ.rangeRestrict
  have hsum : ∀ χ, μ χ = ∑ k, (lam k χ : ℝ) * (β k : ℝ) := by
    intro χ
    have h := congrArg Subtype.val (β.sum_repr (μ.rangeRestrict χ))
    have h' : ((μ.rangeRestrict χ : M) : ℝ) = μ χ := rfl
    rw [h'] at h
    calc μ χ = ((∑ k, β.repr (μ.rangeRestrict χ) k • β k : M) : ℝ) := h.symm
      _ = ∑ k, (lam k χ : ℝ) * (β k : ℝ) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Submodule.coe_smul, zsmul_eq_mul]
        simp [lam, Module.Basis.coord_apply]
  have hinv : ∀ f : X →ₗ[ℤ] X, μ ∘ₗ f = μ → ∀ k, lam k ∘ₗ f = lam k := by
    intro f hf k
    have h : μ.rangeRestrict ∘ₗ f = μ.rangeRestrict := by
      ext χ
      simpa using congrArg (· χ) hf
    simp only [lam, LinearMap.comp_assoc, h]
  have hzero : ∀ χ, μ χ = 0 → ∀ k, lam k χ = 0 := by
    intro χ h k
    have h' : μ.rangeRestrict χ = 0 := Subtype.ext (by simpa using h)
    simp [lam, h']
  let r : Fin m → ℝ := fun k => (β k : ℝ)
  let g : X → (Fin m → ℝ) → ℝ := fun χ y => ∑ k, (lam k χ : ℝ) * y k
  let O : Set (Fin m → ℝ) := ⋂ χ ∈ s.filter (fun χ => μ χ ≠ 0), {y | 0 < g χ y * μ χ}
  have hO : IsOpen O := by
    refine isOpen_biInter_finset fun χ _ => ?_
    exact isOpen_lt continuous_const (by fun_prop)
  have hrO : r ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq]
    intro χ hχ
    have h : g χ r = μ χ := (hsum χ).symm
    rw [h]
    exact mul_self_pos.mpr (Finset.mem_filter.mp hχ).2
  have hdense : DenseRange (Pi.map fun (_ : Fin m) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hO ⟨r, hrO⟩
  let N : ℕ := ∏ k, (q k).den
  have hN : 0 < N := Finset.prod_pos fun k _ => (q k).den_pos
  have hint : ∀ k, ∃ p : ℤ, (p : ℚ) = N * q k := by
    intro k
    obtain ⟨c, hc⟩ : (q k).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    refine ⟨c * (q k).num, ?_⟩
    rw [hc]
    push_cast
    rw [mul_comm ((q k).den : ℚ) (c : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose p hp using hint
  let w : X →ₗ[ℤ] ℤ := ∑ k, p k • lam k
  have hw : ∀ χ, (w χ : ℝ) = N * g χ (Pi.map (fun _ (q : ℚ) => (q : ℝ)) q) := by
    intro χ
    simp only [w, g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum, Pi.map_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg (fun z : ℚ => (z : ℝ)) (hp k)
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
    rw [h]
    ring
  refine ⟨w, fun f hf => ?_, fun χ hχ => ?_⟩
  · ext χ
    simp only [w, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← LinearMap.comp_apply (lam k) f, hinv f hf k]
  · by_cases h0 : μ χ = 0
    · have h : w χ = 0 := by
        simp [w, hzero χ h0]
      simp [h, h0]
    · have hmem : 0 < g χ (Pi.map (fun _ (q : ℚ) => (q : ℝ)) q) * μ χ := by
        have h := hq
        simp only [O, Set.mem_iInter, Set.mem_ofPred_eq] at h
        exact h χ (Finset.mem_filter.mpr ⟨hχ, h0⟩)
      have hpos : 0 < (w χ : ℝ) * μ χ := by
        rw [hw, mul_assoc]
        exact mul_pos (by exact_mod_cast hN) hmem
      refine ⟨?_, ?_⟩
      · rw [← pos_iff_pos_of_mul_pos hpos]
        exact Int.cast_pos.symm
      · refine ⟨fun h => ?_, fun h => absurd h h0⟩
        rw [h] at hpos
        simp at hpos

end Approximation

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The real cocharacter of an integral pairing invariant under the characters' automorphisms
of a transport lies in the fixed apartment. -/
theorem symm_realDirection_mem_flat_of_invariant (t : Transport R k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) {w : D.X →ₗ[ℤ] ℤ}
    (hw : ∀ τ χ, w (t.weight τ χ) = w χ) : e.symm (realDirection w) ∈ t.flat e ∅ := by
  refine ⟨?_, fun τ z => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simp at ha
  · rw [LinearEquiv.apply_symm_apply]
    exact realDirection_baseChange w _ (hw τ) z

namespace Transport

variable (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- **Integral directions with prescribed root signs.** For every point `μ` of the fixed
apartment there is an integral pairing `w` of the characters, invariant under the transport,
whose value on each root has the sign of the inner product of its root vector with `μ` (zero
exactly when that inner product is zero). -/
theorem exists_integral_direction (μ : t.flat e ∅) :
    ∃ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) ∧
      ∀ a : D.I, (0 < w (D.datum.root a) ↔ 0 < ⟪t.rootVector e a, μ⟫) ∧
        (w (D.datum.root a) = 0 ↔ ⟪t.rootVector e a, μ⟫ = 0) := by
  classical
  let μ₀ : D.X →ₗ[ℤ] ℝ := (e μ.val).restrictScalars ℤ ∘ₗ ratMap D.X
  have hμ₀ : ∀ χ, μ₀ χ = e μ.val (ratMap D.X χ) := fun χ => rfl
  have _ := Fintype.ofFinite D.I
  obtain ⟨w, hinv, hsign⟩ :=
    exists_integral_signs μ₀ (Finset.univ.image fun a : D.I => D.datum.root a)
  refine ⟨w, fun τ χ => ?_, fun a => ?_⟩
  · have hf : μ₀ ∘ₗ (t.weight τ).toLinearMap = μ₀ := by
      ext χ'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hμ₀]
      have h := μ.property.2 τ (ratMap D.X χ')
      have hb : (t.weight τ).baseChange ℤ ℚ D.X D.X (ratMap D.X χ') =
          ratMap D.X (t.weight τ χ') := rfl
      rw [hb] at h
      exact h
    exact congrArg (· χ) (hinv _ hf)
  · rw [inner_rootVector, ← hμ₀]
    exact hsign _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

/-- A chosen integral direction for a point `μ` of the fixed apartment: an integral pairing of
the characters, invariant under the transport, with the root signs of `μ`
(`exists_integral_direction`). -/
def integralDirection (μ : t.flat e ∅) : D.X →ₗ[ℤ] ℤ :=
  (t.exists_integral_direction e μ).choose

theorem integralDirection_weight (μ : t.flat e ∅) (τ) (χ : D.X) :
    t.integralDirection e μ (t.weight τ χ) = t.integralDirection e μ χ :=
  (t.exists_integral_direction e μ).choose_spec.1 τ χ

theorem integralDirection_root_pos_iff (μ : t.flat e ∅) (a : D.I) :
    0 < t.integralDirection e μ (D.datum.root a) ↔ 0 < ⟪t.rootVector e a, μ⟫ :=
  ((t.exists_integral_direction e μ).choose_spec.2 a).1

theorem integralDirection_root_eq_zero_iff (μ : t.flat e ∅) (a : D.I) :
    t.integralDirection e μ (D.datum.root a) = 0 ↔ ⟪t.rootVector e a, μ⟫ = 0 :=
  ((t.exists_integral_direction e μ).choose_spec.2 a).2

theorem symm_realDirection_integralDirection_mem_flat (μ : t.flat e ∅) :
    e.symm (realDirection (t.integralDirection e μ)) ∈ t.flat e ∅ :=
  symm_realDirection_mem_flat_of_invariant t e (t.integralDirection_weight e μ)

/-- The point of the fixed apartment of an integral direction with the root signs of `μ` has
the root signs of `μ`. -/
theorem exists_flatDirection (μ : t.flat e ∅) :
    ∃ (w : D.X →ₗ[ℤ] ℤ) (hw : e.symm (realDirection w) ∈ t.flat e ∅),
      (∀ τ χ, w (t.weight τ χ) = w χ) ∧
      ∀ a : D.I, (0 < ⟪t.rootVector e a, t.flatDirection e hw⟫ ↔ 0 < ⟪t.rootVector e a, μ⟫) ∧
        (⟪t.rootVector e a, t.flatDirection e hw⟫ = 0 ↔ ⟪t.rootVector e a, μ⟫ = 0) := by
  obtain ⟨w, hinv, hsign⟩ := t.exists_integral_direction e μ
  refine ⟨w, symm_realDirection_mem_flat_of_invariant t e hinv, hinv, fun a => ?_⟩
  simp only [inner_flatDirection, Int.cast_pos, Int.cast_eq_zero]
  exact hsign a

end Transport

end Langlands.Endoscopy.Weighted.Facet
