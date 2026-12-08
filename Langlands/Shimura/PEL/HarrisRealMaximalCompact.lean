import Langlands.Shimura.PEL.HarrisNormOneMaximalCompact
import Langlands.Automorphic.PlaceComponentFiniteIndexAdmissibility

/-! # A maximal compact subgroup of `GG(ℝ)` containing the compact part of `K_∞`

For central simple unitary data `D` with Harris signature charts `C`, every compact subgroup of
`GG(ℝ)` lies in the slice `|ν| = 1` (`le_normOne_of_isCompact`). The maximal compact subgroup of
that slice containing `K_c = K_∞ ∩ {|ν| = 1}` (`exists_harrisNormOneMaximalCompact`) is therefore a
maximal compact subgroup `harrisRealMaximalCompact D C` of `GG(ℝ)`. The subgroup
`K_∞ ∩ ker ν` is open in it, of index at most two, with explicit coset representatives
(`exists_harrisRealMaximalCompact_cosetRepresentatives`). Consequently a representation of
`GG(ℝ)` admissible relative to `harrisRealMaximalCompact D C` is admissible relative to `K_∞`
(`isAdmissible_archimedeanCentralizer_of_harrisRealMaximalCompact`). No rank condition on the
signature is used.

See `HarrisRealMaximalCompact.md`.
-/

noncomputable section

open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "K∞" => D.archimedeanCentralizer C

omit [IsScalarTower E F A] in
/-- **Compact subgroups lie in the slice `|ν| = 1`.** The multipliers of a compact subgroup of
`GG(ℝ)` form a bounded subgroup of `ℝˣ`, hence have absolute value one. -/
theorem le_normOne_of_isCompact (L : Subgroup G) (hL : IsCompact (L : Set G)) : L ≤ G₁ := by
  have hcont : Continuous fun g : G => ((multiplier σ g : ℝˣ) : ℝ) :=
    Units.continuous_val.comp (Points.continuous_multiplier σ ℝ)
  obtain ⟨M, hM⟩ := (hL.image hcont).isBounded.exists_norm_le
  have hbound (g : G) (hg : g ∈ L) (k : ℕ) : |(multiplier σ g : ℝ)| ^ k ≤ M := by
    have := hM _ ⟨g ^ k, L.pow_mem hg k, rfl⟩
    simpa [map_pow, Units.val_pow_eq_pow_val, Real.norm_eq_abs, abs_pow] using this
  intro g hg
  have h0 : 0 < |(multiplier σ g : ℝ)| := abs_pos.mpr (multiplier σ g).ne_zero
  have habs : |(multiplier σ g : ℝ)| = 1 := by
    rcases lt_trichotomy |(multiplier σ g : ℝ)| 1 with h | h | h
    · exfalso
      have hinv : 1 < |(multiplier σ g⁻¹ : ℝ)| := by
        rw [map_inv, Units.val_inv_eq_inv_val, abs_inv]
        exact (one_lt_inv₀ h0).mpr h
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hinv
      exact (hbound _ (L.inv_mem hg) k).not_gt hk
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M h
      exact (hbound g hg k).not_gt hk
  show (multiplier σ g) ^ 2 = 1
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← sq_abs, habs, one_pow]

/-- A maximal compact subgroup of the slice `|ν| = 1` containing `K_c`, chosen by
`exists_harrisNormOneMaximalCompact`. -/
def harrisNormOneMaximalCompact : Subgroup G₁ :=
  Classical.choose (exists_harrisNormOneMaximalCompact D C)

theorem harrisNormOneMaximalCompact_spec :
    CompactIwasawa.IsMaximalCompact (harrisNormOneMaximalCompact D C) ∧
      harrisNormOneCompact D C ≤ harrisNormOneMaximalCompact D C :=
  Classical.choose_spec (exists_harrisNormOneMaximalCompact D C)

/-- **A maximal compact subgroup of `GG(ℝ)` containing the compact part of `K_∞`**: the image
in `GG(ℝ)` of `harrisNormOneMaximalCompact D C`. -/
def harrisRealMaximalCompact : Subgroup G :=
  (harrisNormOneMaximalCompact D C).map (G₁).subtype

theorem harrisRealMaximalCompact_le_normOne : harrisRealMaximalCompact D C ≤ G₁ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem isCompact_harrisRealMaximalCompact :
    IsCompact (harrisRealMaximalCompact D C : Set G) := by
  rw [harrisRealMaximalCompact, Subgroup.coe_map]
  exact (harrisNormOneMaximalCompact_spec D C).1.1.image continuous_subtype_val

theorem harrisRealMaximalCompact_isMaximalCompact :
    CompactIwasawa.IsMaximalCompact (harrisRealMaximalCompact D C) := by
  refine ⟨isCompact_harrisRealMaximalCompact D C, fun L hL hKL => ?_⟩
  have hL₁ := le_normOne_of_isCompact D L hL
  let L₁ : Subgroup G₁ := L.comap (G₁).subtype
  have hL₁c : IsCompact (L₁ : Set G₁) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hL using 1
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hg
      exact ⟨⟨g, hL₁ hg⟩, hg, rfl⟩
  have hle : harrisNormOneMaximalCompact D C ≤ L₁ := fun x hx => hKL ⟨x, hx, rfl⟩
  have heq := (harrisNormOneMaximalCompact_spec D C).1.2 L₁ hL₁c hle
  ext g
  constructor
  · intro hg
    have hmem : (⟨g, hL₁ hg⟩ : G₁) ∈ L₁ := hg
    rw [heq] at hmem
    exact ⟨_, hmem, rfl⟩
  · intro hg
    exact hKL hg

/-- The compact part `K_∞ ∩ ker ν` of `K_∞` lies in `harrisRealMaximalCompact D C`. -/
theorem archimedeanCentralizer_inf_ker_le_harrisRealMaximalCompact :
    K∞ ⊓ (multiplier σ).ker ≤ harrisRealMaximalCompact D C := by
  rintro g ⟨hg, hν⟩
  have hg₁ : g ∈ G₁ := by
    show (multiplier σ g) ^ 2 = 1
    rw [MonoidHom.mem_ker.mp hν, one_pow]
  exact ⟨⟨g, hg₁⟩, (harrisNormOneMaximalCompact_spec D C).2 hg, rfl⟩

/-- An element of `harrisRealMaximalCompact D C` with positive multiplier lies in `K_∞ ∩ ker ν`:
`harrisNormOneMaximalCompact D C ∩ ker ν` is a compact overgroup of `K_c` with trivial multiplier,
hence equals `K_c` (`harrisNormOneCompact_eq_of_le_ker`). -/
theorem mem_archimedeanCentralizer_inf_ker_of_mem (g : G) (hg : g ∈ harrisRealMaximalCompact D C)
    (hν : 0 < (multiplier σ g : ℝ)) : g ∈ K∞ ⊓ (multiplier σ).ker := by
  obtain ⟨x, hx, rfl⟩ := hg
  let L : Subgroup G₁ :=
    harrisNormOneMaximalCompact D C ⊓ ((multiplier σ).comp (G₁).subtype).ker
  have hLc : IsCompact (L : Set G₁) :=
    (harrisNormOneMaximalCompact_spec D C).1.1.inter_right
      (isClosed_eq ((Points.continuous_multiplier σ ℝ).comp continuous_subtype_val)
        continuous_const)
  have hKL : harrisNormOneCompact D C ≤ L :=
    le_inf (harrisNormOneMaximalCompact_spec D C).2
      fun y hy => multiplier_eq_one_of_mem D C y.1 hy y.2
  have hEq := harrisNormOneCompact_eq_of_le_ker D C L hLc hKL inf_le_right
  have hx1 : multiplier σ x = 1 := by
    have hsq : (multiplier σ x) ^ 2 = 1 := x.2
    have hsqR : ((multiplier σ x : ℝ)) ^ 2 = 1 := by
      have := congrArg (fun u : ℝˣ => (u : ℝ)) hsq
      simpa using this
    have hpos : 0 < (multiplier σ x : ℝ) := hν
    apply Units.ext
    have : (multiplier σ x : ℝ) = 1 := by nlinarith
    simpa using this
  have hxL : x ∈ L := ⟨hx, hx1⟩
  rw [hEq] at hxL
  exact ⟨hxL, hx1⟩

theorem mem_subgroupOf_harrisRealMaximalCompact_iff (x : harrisRealMaximalCompact D C) :
    x ∈ (K∞ ⊓ (multiplier σ).ker).subgroupOf (harrisRealMaximalCompact D C) ↔
      0 < (multiplier σ x : ℝ) := by
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨-, hν⟩
    rw [MonoidHom.mem_ker.mp hν, Units.val_one]
    exact one_pos
  · exact mem_archimedeanCentralizer_inf_ker_of_mem D C x x.2

/-- `K_∞ ∩ ker ν` is open in `harrisRealMaximalCompact D C`: it is the set of elements with
positive multiplier. -/
theorem isOpen_subgroupOf_harrisRealMaximalCompact :
    IsOpen (((K∞ ⊓ (multiplier σ).ker).subgroupOf (harrisRealMaximalCompact D C) :
      Subgroup (harrisRealMaximalCompact D C)) : Set (harrisRealMaximalCompact D C)) := by
  have hset : (((K∞ ⊓ (multiplier σ).ker).subgroupOf (harrisRealMaximalCompact D C) :
      Subgroup (harrisRealMaximalCompact D C)) : Set (harrisRealMaximalCompact D C)) =
      (fun x : harrisRealMaximalCompact D C => (multiplier σ x : ℝ)) ⁻¹' Set.Ioi 0 := by
    ext x
    exact mem_subgroupOf_harrisRealMaximalCompact_iff D C x
  rw [hset]
  exact isOpen_Ioi.preimage
    (Units.continuous_val.comp ((Points.continuous_multiplier σ ℝ).comp continuous_subtype_val))

/-- **Coset representatives.** `K_∞ ∩ ker ν` has one or two right cosets in
`harrisRealMaximalCompact D C`, according to whether that group contains an element of negative
multiplier. -/
theorem exists_harrisRealMaximalCompact_cosetRepresentatives :
    ∃ (m : ℕ) (r : Fin m → harrisRealMaximalCompact D C),
      ∀ x, ∃! j : Fin m,
        x * (r j)⁻¹ ∈ (K∞ ⊓ (multiplier σ).ker).subgroupOf (harrisRealMaximalCompact D C) := by
  have hval (x y : harrisRealMaximalCompact D C) :
      (multiplier σ (x * y⁻¹ : harrisRealMaximalCompact D C) : ℝ) =
        (multiplier σ x : ℝ) * (multiplier σ y : ℝ)⁻¹ := by
    simp [_root_.map_mul, map_inv]
  have hsign (x : harrisRealMaximalCompact D C) :
      (multiplier σ x : ℝ) < 0 ∨ 0 < (multiplier σ x : ℝ) :=
    (multiplier σ x).ne_zero.lt_or_gt
  simp_rw [mem_subgroupOf_harrisRealMaximalCompact_iff, hval]
  by_cases h : ∃ g₀ : harrisRealMaximalCompact D C, (multiplier σ g₀ : ℝ) < 0
  · obtain ⟨g₀, hg₀⟩ := h
    have hg₀' : (multiplier σ g₀ : ℝ)⁻¹ < 0 := inv_lt_zero.mpr hg₀
    refine ⟨2, ![1, g₀], fun x => ?_⟩
    rcases hsign x with hx | hx
    · refine ⟨1, ?_, fun j hj => ?_⟩
      · simpa using mul_pos_of_neg_of_neg hx hg₀'
      · fin_cases j
        · simp at hj
          exact absurd hj hx.not_gt
        · rfl
    · refine ⟨0, ?_, fun j hj => ?_⟩
      · simpa using hx
      · fin_cases j
        · rfl
        · simp at hj
          exact absurd hj (mul_neg_of_pos_of_neg hx hg₀').not_gt
  · simp only [not_exists, not_lt] at h
    refine ⟨1, ![1], fun x => ⟨0, ?_, fun j _ => Subsingleton.elim _ _⟩⟩
    simpa using (hsign x).resolve_left (h x).not_gt

/-- **Admissibility relative to `K_∞`.** A representation of `GG(ℝ)` admissible relative to
`harrisRealMaximalCompact D C` is admissible relative to `K_∞`: it is admissible relative to the
open subgroup `K_∞ ∩ ker ν` of finite index, hence relative to the larger group `K_∞`. -/
theorem isAdmissible_archimedeanCentralizer_of_harrisRealMaximalCompact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (π : G →* (V →L[ℂ] V))
    (h : Langlands.Archimedean.IsAdmissible π (harrisRealMaximalCompact D C)) :
    Langlands.Archimedean.IsAdmissible π K∞ := by
  have : Module.Finite ℚ A := D.finite_rat
  obtain ⟨m, r, hr⟩ := exists_harrisRealMaximalCompact_cosetRepresentatives D C
  exact (h.of_finiteIndex (archimedeanCentralizer_inf_ker_le_harrisRealMaximalCompact D C)
    (isOpen_subgroupOf_harrisRealMaximalCompact D C) r hr).mono inf_le_left

end Langlands.Shimura.KottwitzReal
