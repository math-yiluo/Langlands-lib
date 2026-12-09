import Langlands.Group.GL.UpperBruhatCells
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-!
# Functions supported on a set of cell products in a cover of `GL_r`

Let `q : E → GL_r(R)` be a homomorphism of groups, `H` a subgroup of `E` lying over the diagonal
torus, `N` a subgroup lying over the upper unitriangular group and normalized by `H`, and `N'` a
subgroup lying over the lower unitriangular group, such that `q` is injective on `N` and on `N'`.
Because an upper triangular matrix which is lower unitriangular is the identity, every element of
`E` has at most one decomposition `g = h u l` with `h ∈ H`, `u ∈ N`, `l ∈ N'`. For a character `λ`
of `H` and a function `φ` on `E`, `kpCellVector` is the function with value `λ(h) φ(l)` at
`g = h u l` and `0` off the set `H N N'`. It transforms on the left under `H` by `λ` and is left
invariant under `N`.

These functions serve the construction in the proof of Lemma I.3.1 of Kazhdan and Patterson
(*Metaplectic forms*, printed p. 75) of sections supported near the open Bruhat cell. With `N'`
the conjugate of the lifted upper unitriangular group by a lift of the longest Weyl element, the
values on `N'` of the section factor at the selected torus coset, before the additive character of
the Jacquet integrand is applied, are the values of `φ`. The set `H N N'` need not be open.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear

section Matrices

variable {r : ℕ} {R : Type*} [CommRing R]

/-- An upper triangular matrix which is lower unitriangular is the identity. -/
theorem upperTriangularSubgroup_inf_lowerUnipotent :
    upperTriangularSubgroup r R ⊓ lowerUnipotent r R = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  have hl := (mem_lowerUnipotent_iff r R g).mp hg.2
  apply Units.ext
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hl.1 i j hij]
    simp [ne_of_lt hij]
  · simpa using hl.2 i
  · have hu : g.val.IsUpperTriangular := hg.1
    rw [hu hji]
    simp [ne_of_gt hji]

/-- A diagonal matrix is upper triangular. -/
theorem diagonalMatrixUnits_mem_upperTriangularSubgroup (d : Fin r → Rˣ) :
    GroupScheme.GeneralLinear.diagonalMatrixUnits R d ∈ upperTriangularSubgroup r R := by
  change (Matrix.diagonal fun i => (d i : R)).IsUpperTriangular
  exact Matrix.blockTriangular_diagonal _

/-- A diagonal matrix which is upper unitriangular is the identity. -/
theorem diagonalMatrixUnits_eq_one_of_mem_upperUnipotent {d : Fin r → Rˣ}
    (hd : GroupScheme.GeneralLinear.diagonalMatrixUnits R d ∈ upperUnipotent r R) :
    GroupScheme.GeneralLinear.diagonalMatrixUnits R d = 1 := by
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    exact (hd.2 i).trans (by simp)
  · simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij,
      Matrix.one_apply_ne hij]

end Matrices

variable {E : Type*} [Group E] {r : ℕ} {R : Type*} [CommRing R]
  (q : E →* Langlands.GeneralLinear r R) (H N N' : Subgroup E)

/-- The data of cell coordinates `g = h u l` on the set `H N N'` of products, lying over
`T N N⁻` in `GL_r(R)`: `H` lies over the diagonal torus, `N` over the upper unitriangular group and `N'` over the lower unitriangular
group, `q` is injective on `N` and on `N'`, and `H` normalizes `N`. -/
structure IsKPCellData : Prop where
  torus : ∀ h ∈ H, q h ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range
  upper : ∀ u ∈ N, q u ∈ upperUnipotent r R
  lower : ∀ l ∈ N', q l ∈ lowerUnipotent r R
  upper_ker : ∀ u ∈ N, q u = 1 → u = 1
  lower_ker : ∀ l ∈ N', q l = 1 → l = 1
  normalizes : ∀ h ∈ H, ∀ u ∈ N, h * u * h⁻¹ ∈ N

variable {q H N N'}

/-- Uniqueness of the decomposition `g = h u l` with `h` over the diagonal torus, `u ∈ N` and
`l ∈ N'`. -/
theorem IsKPCellData.eq_of_mul_eq_of_torus (hc : IsKPCellData q H N N') {h h' u u' l l' : E}
    (hh : q h ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range)
    (hh' : q h' ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range)
    (hu : u ∈ N) (hu' : u' ∈ N) (hl : l ∈ N') (hl' : l' ∈ N')
    (he : h * u * l = h' * u' * l') : h = h' ∧ u = u' ∧ l = l' := by
  have hB (x : E) (hx : q x ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range) (y : E)
      (hy : y ∈ N) : q (x * y) ∈ upperTriangularSubgroup r R := by
    obtain ⟨d, hd⟩ := hx
    rw [map_mul, ← hd]
    exact mul_mem (diagonalMatrixUnits_mem_upperTriangularSubgroup d)
      (upperUnipotent_le_upperTriangular r R (hc.upper y hy))
  have hll : l' * l⁻¹ = (h' * u')⁻¹ * (h * u) := by
    rw [show h * u = h' * u' * l' * l⁻¹ by rw [← he]; group]
    group
  have hq : q (l' * l⁻¹) = 1 := by
    have h1 : q (l' * l⁻¹) ∈ upperTriangularSubgroup r R ⊓ lowerUnipotent r R := by
      refine Subgroup.mem_inf.mpr ⟨?_, hc.lower _ (mul_mem hl' (inv_mem hl))⟩
      rw [hll, map_mul, map_inv]
      exact mul_mem (inv_mem (hB h' hh' u' hu')) (hB h hh u hu)
    rwa [upperTriangularSubgroup_inf_lowerUnipotent, Subgroup.mem_bot] at h1
  have hl1 : l = l' := by
    have := hc.lower_ker _ (mul_mem hl' (inv_mem hl)) hq
    exact (mul_inv_eq_one.mp this).symm
  subst hl1
  have he' : h * u = h' * u' := mul_right_cancel he
  have hdu : h'⁻¹ * h = u' * u⁻¹ := by
    rw [show h = h' * u' * u⁻¹ by rw [← he']; group]
    group
  have hqu : q (u' * u⁻¹) = 1 := by
    have ht : q (h'⁻¹ * h) ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range := by
      rw [map_mul, map_inv]
      exact mul_mem (inv_mem hh') hh
    obtain ⟨d, hd⟩ := ht
    have hdu' : GroupScheme.GeneralLinear.diagonalMatrixUnits R d ∈ upperUnipotent r R := by
      rw [hd, hdu]
      exact hc.upper _ (mul_mem hu' (inv_mem hu))
    rw [← hdu, ← hd]
    exact diagonalMatrixUnits_eq_one_of_mem_upperUnipotent hdu'
  have hu1 : u = u' := by
    have := hc.upper_ker _ (mul_mem hu' (inv_mem hu)) hqu
    exact (mul_inv_eq_one.mp this).symm
  subst hu1
  exact ⟨mul_right_cancel he', rfl, rfl⟩

/-- Uniqueness of the decomposition `g = h u l` in the cell. -/
theorem IsKPCellData.eq_of_mul_eq (hc : IsKPCellData q H N N') {h h' u u' l l' : E}
    (hh : h ∈ H) (hh' : h' ∈ H) (hu : u ∈ N) (hu' : u' ∈ N) (hl : l ∈ N') (hl' : l' ∈ N')
    (he : h * u * l = h' * u' * l') : h = h' ∧ u = u' ∧ l = l' :=
  hc.eq_of_mul_eq_of_torus (hc.torus h hh) (hc.torus h' hh') hu hu' hl hl' he

variable (H N N')

/-- The set `H N N'` of products `h u l` in cell coordinates (`h ∈ H`, `u ∈ N`, `l ∈ N'`). -/
def kpCellSet : Set E :=
  {g | ∃ (h : H) (u : N) (l : N'), g = h * u * l}

open Classical in
/-- The function with value `λ(h) φ(l)` at `g = h u l` (`h ∈ H`, `u ∈ N`, `l ∈ N'`) and `0` off
the set `H N N'`. Its values do not depend on the decomposition under `IsKPCellData`. -/
noncomputable def kpCellVector (lam : H →* ℂˣ) (φ : E → ℂ) (g : E) : ℂ :=
  if hg : ∃ (h : H) (u : N) (l : N'), g = h * u * l then
    (lam hg.choose : ℂ) * φ (hg.choose_spec.choose_spec.choose : E)
  else 0

variable {H N N'} (lam : H →* ℂˣ) (φ : E → ℂ)

theorem kpCellVector_apply (hc : IsKPCellData q H N N') (h : H) (u : N) (l : N') :
    kpCellVector H N N' lam φ ((h : E) * u * l) = (lam h : ℂ) * φ l := by
  have hg : ∃ (h' : H) (u' : N) (l' : N'), (h : E) * u * l = h' * u' * l' := ⟨h, u, l, rfl⟩
  rw [kpCellVector, dite_eq_left hg]
  obtain ⟨h1, -, h3⟩ := hc.eq_of_mul_eq h.2 hg.choose.2 u.2 hg.choose_spec.choose.2 l.2
    hg.choose_spec.choose_spec.choose.2 hg.choose_spec.choose_spec.choose_spec
  rw [← h3, show hg.choose = h from Subtype.ext h1.symm]

theorem kpCellVector_eq_zero {g : E} (hg : g ∉ kpCellSet H N N') :
    kpCellVector H N N' lam φ g = 0 :=
  dite_eq_right hg

theorem kpCellVector_of_mem_lower (hc : IsKPCellData q H N N') (l : N') :
    kpCellVector H N N' lam φ l = φ l := by
  simpa using kpCellVector_apply lam φ hc 1 1 l

theorem exists_of_kpCellVector_ne_zero (hc : IsKPCellData q H N N') {g : E}
    (hg : kpCellVector H N N' lam φ g ≠ 0) :
    ∃ (h : H) (u : N) (l : N'), g = h * u * l ∧ φ l ≠ 0 := by
  by_cases hmem : g ∈ kpCellSet H N N'
  · obtain ⟨h, u, l, rfl⟩ := hmem
    refine ⟨h, u, l, rfl, fun h0 => hg ?_⟩
    rw [kpCellVector_apply lam φ hc, h0, mul_zero]
  · exact absurd (kpCellVector_eq_zero lam φ hmem) hg

/-- Left law under `H`. -/
theorem kpCellVector_mul_left (hc : IsKPCellData q H N N') (h₀ : H) (g : E) :
    kpCellVector H N N' lam φ (h₀ * g) = (lam h₀ : ℂ) * kpCellVector H N N' lam φ g := by
  by_cases hmem : g ∈ kpCellSet H N N'
  · obtain ⟨h, u, l, rfl⟩ := hmem
    rw [kpCellVector_apply lam φ hc, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul,
      kpCellVector_apply lam φ hc, map_mul, Units.val_mul, mul_assoc]
  · have hmem' : (h₀ : E) * g ∉ kpCellSet H N N' := by
      rintro ⟨h, u, l, he⟩
      refine hmem ⟨h₀⁻¹ * h, u, l, ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_assoc, ← mul_assoc (h : E), ← he]
      group
    rw [kpCellVector_eq_zero lam φ hmem, kpCellVector_eq_zero lam φ hmem', mul_zero]

/-- Left invariance under `N`. -/
theorem kpCellVector_unipotent_mul (hc : IsKPCellData q H N N') {u₀ : E} (hu₀ : u₀ ∈ N)
    (g : E) : kpCellVector H N N' lam φ (u₀ * g) = kpCellVector H N N' lam φ g := by
  have hconj (h : H) {u : E} (hu : u ∈ N) : (h : E)⁻¹ * u * h ∈ N := by
    simpa using hc.normalizes _ (inv_mem h.2) u hu
  by_cases hmem : g ∈ kpCellSet H N N'
  · obtain ⟨h, u, l, rfl⟩ := hmem
    have he : u₀ * ((h : E) * u * l) =
        (h : E) * (⟨(h : E)⁻¹ * u₀ * h * u, mul_mem (hconj h hu₀) u.2⟩ : N) * l := by
      simp only
      group
    rw [he, kpCellVector_apply lam φ hc, kpCellVector_apply lam φ hc]
  · have hmem' : u₀ * g ∉ kpCellSet H N N' := by
      rintro ⟨h, u, l, he⟩
      refine hmem ⟨h, ⟨(h : E)⁻¹ * u₀⁻¹ * h * u, mul_mem (hconj h (inv_mem hu₀)) u.2⟩, l, ?_⟩
      simp only
      rw [show g = u₀⁻¹ * (u₀ * g) by group, he]
      group
    rw [kpCellVector_eq_zero lam φ hmem, kpCellVector_eq_zero lam φ hmem']

/-- Right translation by `N'` translates the function `φ`. -/
theorem kpCellVector_mul_lower (hc : IsKPCellData q H N N') {l₀ : E} (hl₀ : l₀ ∈ N') (g : E) :
    kpCellVector H N N' lam φ (g * l₀) =
      kpCellVector H N N' lam (fun l => φ (l * l₀)) g := by
  by_cases hmem : g ∈ kpCellSet H N N'
  · obtain ⟨h, u, l, rfl⟩ := hmem
    rw [mul_assoc, ← Subgroup.coe_mul (x := l) (y := ⟨l₀, hl₀⟩), kpCellVector_apply lam φ hc,
      kpCellVector_apply lam _ hc]
    rfl
  · have hmem' : g * l₀ ∉ kpCellSet H N N' := by
      rintro ⟨h, u, l, he⟩
      refine hmem ⟨h, u, l * ⟨l₀, hl₀⟩⁻¹, ?_⟩
      rw [show g = g * l₀ * l₀⁻¹ by group, he]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [kpCellVector_eq_zero lam φ hmem', kpCellVector_eq_zero lam _ hmem]

/-- If the value at `τ l` is nonzero, with `τ` over the diagonal torus and `l ∈ N'`, then
`τ ∈ H`. -/
theorem mem_of_kpCellVector_mul_ne_zero (hc : IsKPCellData q H N N') {τ l : E}
    (hτ : q τ ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range) (hl : l ∈ N')
    (hne : kpCellVector H N N' lam φ (τ * l) ≠ 0) : τ ∈ H := by
  obtain ⟨h, u, l', he, -⟩ := exists_of_kpCellVector_ne_zero lam φ hc hne
  have he' : τ * 1 * l = h * u * l' := by rw [mul_one, he]
  obtain ⟨h1, -, -⟩ := hc.eq_of_mul_eq_of_torus hτ (hc.torus h h.2) (one_mem N) u.2 hl l'.2 he'
  rw [h1]
  exact h.2

section Level

variable (K' : Subgroup E)

variable (H N N') in
/-- The cell factorization condition on a subgroup `K'`: every element of `K'` is a product
`h u l` with `h ∈ H ∩ K'`, `u ∈ N` and `l ∈ N' ∩ K'`, that is, `K' ⊆ (H ∩ K') N (N' ∩ K')`. -/
def IsKPCellFactorization : Prop :=
  ∀ k ∈ K', ∃ h : H, (h : E) ∈ K' ∧ ∃ (u : N) (l : N'), (l : E) ∈ K' ∧ k = h * u * l

variable {K' lam}

/-- With `φ` the indicator function of `K'`, the value at `h u k` with `k ∈ K'` is `λ(h)`. -/
theorem kpCellVector_indicator_apply (hc : IsKPCellData q H N N')
    (hK : IsKPCellFactorization H N N' K') (hlam : ∀ h : H, (h : E) ∈ K' → lam h = 1)
    (h : H) (u : N) {k : E} (hk : k ∈ K') :
    kpCellVector H N N' lam ((K' : Set E).indicator 1) ((h : E) * u * k) = lam h := by
  obtain ⟨h₁, hh₁, u₁, l₁, hl₁, rfl⟩ := hK k hk
  have hu : (h₁ : E)⁻¹ * u * h₁ * u₁ ∈ N :=
    mul_mem (by simpa using hc.normalizes _ (inv_mem h₁.2) u u.2) u₁.2
  have he : (h : E) * u * ((h₁ : E) * u₁ * l₁) =
      ((h * h₁ : H) : E) * (⟨_, hu⟩ : N) * l₁ := by
    simp only [Subgroup.coe_mul]
    group
  rw [he, kpCellVector_apply lam _ hc, map_mul, hlam h₁ hh₁, mul_one,
    Set.indicator_of_mem (show (l₁ : E) ∈ (K' : Set E) from hl₁), Pi.one_apply, mul_one]

/-- With `φ` the indicator function of `K'`, the function is right invariant under `K'`. -/
theorem kpCellVector_indicator_mul_right (hc : IsKPCellData q H N N')
    (hK : IsKPCellFactorization H N N' K') (hlam : ∀ h : H, (h : E) ∈ K' → lam h = 1)
    (g : E) {k : E} (hk : k ∈ K') :
    kpCellVector H N N' lam ((K' : Set E).indicator 1) (g * k) =
      kpCellVector H N N' lam ((K' : Set E).indicator 1) g := by
  have hsupp : ∀ x : E, kpCellVector H N N' lam ((K' : Set E).indicator 1) x ≠ 0 →
      ∃ (h : H) (u : N) (k₀ : E), k₀ ∈ K' ∧ x = h * u * k₀ := by
    intro x hx
    obtain ⟨h, u, l, rfl, hl⟩ := exists_of_kpCellVector_ne_zero lam _ hc hx
    exact ⟨h, u, l, Set.mem_of_indicator_ne_zero hl, rfl⟩
  by_cases hg : ∃ (h : H) (u : N) (k₀ : E), k₀ ∈ K' ∧ g = h * u * k₀
  · obtain ⟨h, u, k₀, hk₀, rfl⟩ := hg
    rw [mul_assoc _ k₀, kpCellVector_indicator_apply hc hK hlam h u (mul_mem hk₀ hk),
      kpCellVector_indicator_apply hc hK hlam h u hk₀]
  · have h0 : kpCellVector H N N' lam ((K' : Set E).indicator 1) g = 0 := by
      by_contra hne
      exact hg (hsupp g hne)
    rw [h0]
    by_contra hne
    obtain ⟨h, u, k₀, hk₀, he⟩ := hsupp _ hne
    refine hg ⟨h, u, k₀ * k⁻¹, mul_mem hk₀ (inv_mem hk), ?_⟩
    rw [show g = g * k * k⁻¹ by group, he]
    group

end Level

end Langlands.KazhdanPatterson
