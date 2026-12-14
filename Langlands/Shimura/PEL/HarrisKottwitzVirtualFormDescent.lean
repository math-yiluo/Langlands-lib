import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormComparison

/-! # Descent of the normalized pairing along a periodic embedding -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J L V S : Type} [Field J] [Field L] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S]

/-- One step and one full period of a pairing in the unramified frame. -/
structure FormLaw (σ : L ≃+* L) (Φ : V → V) (r : ℕ) (m μ : L) (B : V → V → L) : Prop where
  step : ∀ x y, m * B (Φ x) (Φ y) = σ (B x y)
  period : ∀ x y, μ * B (Φ^[r] x) (Φ^[r] y) = B x y

variable {σ : L ≃+* L} {Φ : V → V} {r : ℕ} {m μ : L}
    {B H : V → V → L}

omit [AddCommGroup V] in
/-- The ratio of any two values, with nonzero denominator, is periodic. -/
theorem FormLaw.ratio (hb : FormLaw σ Φ r m μ B) (hh : FormLaw σ Φ r m μ H)
    (hm : m ≠ 0) (x y u v : V) (hn : H u v ≠ 0) :
    (⇑σ)^[r] (B x y / H u v) = B x y / H u v := by
  let z := B x y / H u v
  have h (n : ℕ) : B (Φ^[n] x) (Φ^[n] y) = (⇑σ)^[n] z * H (Φ^[n] u) (Φ^[n] v) := by
    induction n with
    | zero => exact (div_mul_cancel₀ _ hn).symm
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      apply mul_left_cancel₀ hm
      rw [hb.step, ih, map_mul, mul_left_comm m, hh.step]
  apply (eq_div_iff hn).mpr
  change (⇑σ)^[r] z * H u v = B x y
  rw [← hb.period x y, h, ← hh.period u v, mul_left_comm μ]

variable (η : V →ₗ[J] Module.Dual L S) (F : Module.Dual L S →ₗ[L] S) (d : Lˣ)

/-- Divide evaluation against the lifted form by the common scalar. -/
def normalized (x y : V) : L := η x (F (η y)) / d.val
/-- Transfer the Frobenius and period conditions from the frame and the
form operator to the normalized pairing. -/
theorem normalized_law (q : L) (hd : σ d.val * m = q * d.val)
    (T : S → S) (π : S →ₗ[L] S)
    (hT : ∀ x z, η (Φ x) (T z) = σ (η x z))
    (hπ : ∀ x z, η (Φ^[r] x) (π z) = η x z)
    (hF : ∀ f g : Module.Dual L S, (∀ z, g (T z) = σ (f z)) → T (F f) = q • F g)
    (hP : ∀ f : Module.Dual L S, π (F (f.comp π)) = μ • F f) :
    FormLaw σ Φ r m μ (normalized η F d) := by
  constructor
  · intro x y
    have hx := hT x (F (η y))
    rw [hF _ _ (hT y), map_smul, smul_eq_mul] at hx
    unfold normalized
    rw [map_div₀, ← hx, ← mul_div_assoc, div_eq_div_iff d.ne_zero ((map_ne_zero_iff _ σ.injective).mpr d.ne_zero)]
    calc
      _ = (σ d.val * m) * η (Φ x) (F (η (Φ y))) := by ring
      _ = _ := by rw [hd]; ring
  · intro x y
    have hy : (η (Φ^[r] y)).comp π = η y := LinearMap.ext (hπ y)
    have hp := hP (η (Φ^[r] y))
    rw [hy] at hp
    have hx := hπ x (F (η y))
    rw [hp, map_smul, smul_eq_mul] at hx
    unfold normalized
    rw [← mul_div_assoc, hx]


theorem exists_descended
    (h : ∀ x y, normalized η F d x y ∈ (algebraMap J L).range) :
    ∃ B : LinearMap.BilinForm J V, ∀ x y, η x (F (η y)) = d.val * algebraMap J L (B x y) := by
  choose b hb using h
  have ht (x y : V) : η x (F (η y)) = d.val * algebraMap J L (b x y) := by
    rw [hb, normalized, mul_div_cancel₀ _ d.ne_zero]
  refine ⟨LinearMap.mk₂ J b ?_ ?_ ?_ ?_, ht⟩
  · intro x y z
    apply (algebraMap J L).injective
    rw [map_add, hb, hb, hb, normalized, normalized, normalized, map_add, LinearMap.add_apply, add_div]
  · intro c x y
    apply (algebraMap J L).injective
    rw [smul_eq_mul, map_mul, hb, hb, normalized, normalized, map_smul,
      ← IsScalarTower.algebraMap_smul L c (η x), LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  · intro x y z
    apply (algebraMap J L).injective
    rw [map_add, hb, hb, hb, normalized, normalized, normalized, map_add, map_add, map_add, add_div]
  · intro c x y
    apply (algebraMap J L).injective
    rw [smul_eq_mul, map_mul, hb, hb, normalized, normalized, map_smul,
      ← IsScalarTower.algebraMap_smul L c (η y), map_smul, map_smul, smul_eq_mul, mul_div_assoc]

theorem FormLaw.descend (hb : FormLaw σ Φ r m μ (normalized η F d))
    (H : LinearMap.BilinForm J V) (hh : FormLaw σ Φ r m μ (fun x y => algebraMap J L (H x y)))
    (hm : m ≠ 0) (hn : ∃ u v, H u v ≠ 0)
    (hp : ∀ z, z ∈ (algebraMap J L).range ↔ (⇑σ)^[r] z = z) :
    ∃ B : LinearMap.BilinForm J V, ∀ x y, η x (F (η y)) = d.val * algebraMap J L (B x y) := by
  obtain ⟨u, v, huv⟩ := hn
  apply exists_descended
  intro x y
  have hne := (map_ne_zero_iff _ (algebraMap J L).injective).mpr huv
  have hd := (hp _).mpr (hb.ratio hh hm x y u v hne)
  simpa only [div_mul_cancel₀ _ hne] using
    (algebraMap J L).range.mul_mem hd (RingHom.mem_range_self _ (H u v))

variable (C : LinearMap.BilinForm J V)
    (hc : ∀ x y, η x (F (η y)) = d.val * algebraMap J L (C x y))
include hc in
theorem descended_perfect [FiniteDimensional J V] (hi : Function.Injective η)
    (hs : Submodule.span L (Set.range η) = ⊤) (hf : Function.Surjective F) : C.IsPerfPair := by
  have hi' : Function.Injective C := by
    intro x y h
    apply hi
    apply LinearMap.ext
    intro z
    obtain ⟨l, rfl⟩ := hf z
    have he : (η x).comp F = (η y).comp F := by
      apply LinearMap.ext_on hs
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, hc, h]
    exact LinearMap.congr_fun he l
  apply LinearMap.IsPerfPair.of_bijective
  exact ⟨hi', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi'⟩

include hc in
theorem descended_alt (ha : ∀ l : Module.Dual L S, l (F l) = 0) : C.IsAlt := by
  intro x
  apply (algebraMap J L).injective
  apply mul_left_cancel₀ d.ne_zero
  rw [← hc, ha, map_zero, mul_zero]

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
