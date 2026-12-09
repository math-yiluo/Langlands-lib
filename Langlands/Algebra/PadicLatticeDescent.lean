import Langlands.Algebra.PadicLatticeCommensurability
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Integral lattices with a prescribed p-adic span -/

noncomputable section

open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Algebra.PadicLattice

variable (p : ℕ) [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ_[p] W] [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
    [Module ℚ W] [IsScalarTower ℚ ℚ_[p] W]
    (f : V →ₗ[ℚ] W)

/-- The `ℤ_p`-span of the image of an integer lattice. -/
def padicSpan (L : Submodule ℤ V) : Submodule ℤ_[p] W :=
  Submodule.span ℤ_[p] (f '' (L : Set V))

omit [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] [IsScalarTower ℚ ℚ_[p] W] in
theorem padicSpan_mono {L M : Submodule ℤ V} (h : L ≤ M) :
    padicSpan p f L ≤ padicSpan p f M :=
  Submodule.span_mono (Set.image_mono h)

private theorem padicSpan_isLattice (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    (hf : Submodule.span ℚ_[p] (Set.range f) = ⊤) :
    Submodule.IsLattice ℚ_[p] (padicSpan p f L) where
  fg := by
    obtain ⟨s, hs⟩ := Submodule.IsLattice.fg (A := ℚ) (M := L)
    rw [padicSpan, ← hs]
    let fℤ := f.restrictScalars ℤ
    change (Submodule.span ℤ_[p]
      (Submodule.map fℤ (Submodule.span ℤ (s : Set V)) : Set W)).FG
    rw [← Submodule.span_image fℤ, Submodule.span_span_of_tower ℤ ℤ_[p]]
    exact Submodule.fg_span (s.finite_toSet.image fℤ)
  span_eq_top := by
    rw [padicSpan, Submodule.span_span_of_tower ℤ_[p] ℚ_[p]]
    have h : Submodule.span ℚ (f '' (L : Set V)) = LinearMap.range f := by
      rw [Submodule.span_image, Submodule.IsLattice.span_eq_top (A := ℚ), Submodule.map_top]
    rw [← Submodule.span_span_of_tower ℚ ℚ_[p], h]
    exact hf

private theorem padicSpan_smul (L : Submodule ℤ V) (q : ℚˣ) :
    padicSpan p f (q • L) =
      Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom q • padicSpan p f L := by
  rw [padicSpan, padicSpan, Submodule.smul_span]
  congr 1
  ext x
  have h (y : V) :
      f (q • y) = (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom q) • f y := by
    change f ((q : ℚ) • y) = (algebraMap ℚ ℚ_[p] (q : ℚ)) • f y
    rw [map_smul, algebraMap_smul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y q L).mp hy
    exact ⟨f z, ⟨z, hz, rfl⟩, (h z).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨q • y, Submodule.smul_mem_pointwise_smul y q L hy, h y⟩

omit [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] [IsScalarTower ℚ ℚ_[p] W] in
private theorem exists_sub_mem_padicSpan (L : Submodule ℤ V) (n : ℕ)
    {x : W} (hx : x ∈ padicSpan p f L) :
    ∃ y ∈ L, ∃ z ∈ padicSpan p f L, x - f y = (p : ℤ_[p]) ^ n • z := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨y, hy, 0, (padicSpan p f L).zero_mem, by simp⟩
  | zero =>
    exact ⟨0, L.zero_mem, 0, (padicSpan p f L).zero_mem, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y, hy, z, hz, he⟩ := hx
    obtain ⟨y', hy', z', hz', he'⟩ := hx'
    refine ⟨y + y', L.add_mem hy hy', z + z', (padicSpan p f L).add_mem hz hz', ?_⟩
    rw [map_add, smul_add, ← he, ← he']
    abel
  | smul r x _ hx =>
    obtain ⟨y, hy, z, hz, he⟩ := hx
    let m := r.appr n
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n r)
    have hfy : f y ∈ padicSpan p f L := Submodule.subset_span ⟨y, hy, rfl⟩
    refine ⟨m • y, L.nsmul_mem hy _, q • f y + r • z,
      (padicSpan p f L).add_mem ((padicSpan p f L).smul_mem q hfy)
        ((padicSpan p f L).smul_mem r hz), ?_⟩
    calc
      r • x - f (m • y) = (r - (m : ℤ_[p])) • f y + r • (x - f y) := by
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], sub_smul, smul_sub]
        abel
      _ = (p : ℤ_[p]) ^ n • (q • f y + r • z) := by
        rw [hq, he, mul_smul, smul_add, smul_comm r ((p : ℤ_[p]) ^ n)]

/-- Among the integer lattices cut out by intersecting a dilation of `L` with
the inverse image of `Λ`, one has p-adic span exactly `Λ`. -/
theorem exists_integralLattice_of_padicSpan (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    (hf : Submodule.span ℚ_[p] (Set.range f) = ⊤)
    (Λ : Submodule ℤ_[p] W) [Submodule.IsLattice ℚ_[p] Λ] :
    ∃ q : ℚˣ,
      let M := (q • L) ⊓ (Λ.restrictScalars ℤ).comap (f.restrictScalars ℤ)
      Submodule.IsLattice ℚ M ∧ padicSpan p f M = Λ := by
  let Lp := padicSpan p f L
  let : Submodule.IsLattice ℚ_[p] Lp := padicSpan_isLattice p f L hf
  obtain ⟨k, hLower, hUpper⟩ := Langlands.exists_padicLatticeBound p Lp Λ
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let q := Units.mk0 (((p ^ k : ℕ) : ℚ)) (by exact_mod_cast pow_ne_zero k hp)
  let qp := Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom q
  let U := q⁻¹ • L
  let V₀ := q • L
  let M := U ⊓ (Λ.restrictScalars ℤ).comap (f.restrictScalars ℤ)
  have hq (y : V) : q • y = (p ^ k : ℕ) • y := Nat.cast_smul_eq_nsmul ℚ _ _
  have hqp (z : W) : qp • z = (p ^ k : ℕ) • z := by
    change (algebraMap ℚ ℚ_[p] ((p ^ k : ℕ) : ℚ)) • z = _
    rw [map_natCast, Nat.cast_smul_eq_nsmul]
  have hqp' (z : W) : (p : ℤ_[p]) ^ k • z = qp • z := by
    rw [hqp, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hVU : V₀ ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨q • q • y, ?_, inv_smul_smul q (q • y)⟩
    rw [hq, hq]
    exact L.nsmul_mem (L.nsmul_mem hy _) _
  have hVΛ : padicSpan p f V₀ ≤ Λ := by
    rw [padicSpan_smul]
    rintro _ ⟨z, hz, rfl⟩
    change qp • z ∈ Λ
    rw [hqp z]
    exact hLower z hz
  have hΛU : Λ ≤ padicSpan p f U := by
    intro z hz
    rw [padicSpan_smul, map_inv]
    exact ⟨qp • z, (hqp z).symm ▸ hUpper z hz, inv_smul_smul qp z⟩
  have hVM : V₀ ≤ M := fun y hy =>
    ⟨hVU hy, hVΛ (Submodule.subset_span ⟨y, hy, rfl⟩)⟩
  refine ⟨q⁻¹, Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ hVM ?_, ?_⟩
  · let : IsNoetherian ℤ U :=
      isNoetherian_of_fg_of_noetherian U (Submodule.IsLattice.fg (A := ℚ))
    let : IsNoetherian ℤ M :=
      isNoetherian_of_injective (Submodule.inclusion (inf_le_left : M ≤ U))
      (Submodule.inclusion_injective _)
    exact Module.Finite.iff_fg.mp inferInstance
  · apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
    · intro x hx
      obtain ⟨y, hy, z, hz, hDiff⟩ := exists_sub_mem_padicSpan p f U (k + k) (hΛU hx)
      have hDiffV : x - f y ∈ padicSpan p f V₀ := by
        rw [hDiff, pow_add, mul_smul, hqp', hqp']
        have hz' : z ∈ qp⁻¹ • Lp := by
          simpa only [U, padicSpan_smul, map_inv] using hz
        obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z qp⁻¹ Lp).mp hz'
        rw [smul_inv_smul, padicSpan_smul]
        exact Submodule.smul_mem_pointwise_smul w qp Lp hw
      have hyΛ : f y ∈ Λ := by
        simpa only [sub_sub_cancel] using Λ.sub_mem hx (hVΛ hDiffV)
      rw [← sub_add_cancel x (f y)]
      exact (padicSpan p f M).add_mem (padicSpan_mono p f hVM hDiffV)
        (Submodule.subset_span ⟨y, ⟨hy, hyΛ⟩, rfl⟩)

#print axioms exists_integralLattice_of_padicSpan

end Langlands.Algebra.PadicLattice
