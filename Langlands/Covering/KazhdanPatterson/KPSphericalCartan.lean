import Langlands.Covering.KazhdanPatterson.KPSphericalModel
import Langlands.Covering.KazhdanPatterson.SphericalCosetFunctions
import Langlands.Group.GL.CartanProof

/-! # Cartan bases for spherical functions with a central character -/

noncomputable section

namespace Langlands.GeneralLinear.Iwasawa

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {ϖ : Fˣ}

/-- Every field unit is a power of the uniformizer times an integral unit. -/
theorem exists_zpow_mul_unit (hϖ : IsUniformizingElement v ϖ) (a : Fˣ) :
    ∃ (l : ℤ) (u : Fˣ), v (u : F) = 1 ∧ a = ϖ ^ l * u := by
  obtain ⟨l, hl⟩ := hϖ.2 (a : F) a.ne_zero
  refine ⟨l, (ϖ ^ l)⁻¹ * a, ?_, by rw [mul_inv_cancel_left]⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul, map_inv₀,
    map_zpow₀, ← hl, inv_mul_cancel₀ ((v.ne_zero_iff).mpr a.ne_zero)]

/-- Addition of exponent tuples gives multiplication of the corresponding diagonals. -/
theorem torus_add {r : ℕ} (a b : Fin r → ℤ) :
    torus ϖ (a + b) = torus ϖ a * torus ϖ b := by
  rw [torus, torus, torus, ← map_mul]
  congr 1
  funext i
  exact zpow_add _ _ _

end Langlands.GeneralLinear.Iwasawa

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor GeneralLinear.TorusConjugateIntegral
open Multiplicative

/-- The dominant exponent tuples modulo common scalar translations, represented with last
coordinate zero. -/
def SphericalDominantExponents (m : ℕ) :=
  {b : Fin (m + 1) → ℤ // Antitone b ∧ b (Fin.last m) = 0}

namespace CoverSphericalModel

variable {F Γ₀ E C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] [Group E] [Group C]
  {v : Valuation F Γ₀} {m : ℕ} (M : CoverSphericalModel v m E C)

theorem commute_ζ (z : C) (g : E) : Commute (M.ζ z) g := M.ζ_comm z g

theorem sphericalCosetFunction_exists_t (b : Multiplicative (Fin (m + 1) → ℤ)) (a : ℂ) :
    ∃ φ, IsSphericalCosetFunction M.κ.range M.ζ M.χ (M.t b) a φ := by
  apply sphericalCosetFunction_exists _ _ M.commute_ζ
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ c h
  exact M.χ_eq_one_of_t_conj b p q c h

/-- A commutator with nontrivial central character forces every spherical function to vanish
at the representative. -/
theorem sphericalHeckeFunction_vanish_of_conj {φ : E → ℂ}
    (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ) {x : E}
    (k : integralSubgroup v.integer m) {z : C}
    (h : M.κ k * x * (M.κ k)⁻¹ = M.ζ z * x) (hz : M.χ z ≠ 1) : φ x = 0 := by
  have hval := hφ.1 (M.κ k) ⟨k, rfl⟩ (M.κ k)⁻¹ (inv_mem ⟨k, rfl⟩) x
  rw [h, hφ.2.1] at hval
  by_contra hn
  apply hz
  apply inv_eq_one.mp
  apply Units.ext
  exact mul_right_cancel₀ hn (hval.trans (one_mul _).symm)

/-- The nonzero values of a spherical function lie on cells for the lifted power lattice. -/
theorem exists_sphericalCell_t {φ : E → ℂ}
    (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ) {g : E} (hg : φ g ≠ 0) :
    ∃ b, g ∈ sphericalCell M.κ.range M.ζ (M.t b) := by
  obtain ⟨lam, _, k₁, hk₁, k₂, hk₂, h⟩ :=
    GeneralLinear.Cartan.exists_cartan M.hϖ (m + 1) (M.proj g)
  let p : integralSubgroup v.integer m := ⟨k₁, hk₁⟩
  let q : integralSubgroup v.integer m := ⟨k₂, hk₂⟩
  let x := (M.κ p)⁻¹ * g * (M.κ q)⁻¹
  have hx : M.proj x = torus M.ϖ lam := by
    change M.proj ((M.κ p)⁻¹ * g * (M.κ q)⁻¹) = _
    simp only [map_mul, map_inv, M.proj_κ, h]
    change k₁⁻¹ * (k₁ * torus M.ϖ lam * k₂) * k₂⁻¹ = _
    group
  have hxφ : φ x ≠ 0 := by
    change φ ((M.κ p)⁻¹ * g * (M.κ q)⁻¹) ≠ 0
    rw [hφ.1 _ (inv_mem ⟨p, rfl⟩) _ (inv_mem ⟨q, rfl⟩)]
    exact hg
  rcases M.dichotomy x lam hx with ⟨d, hd, z, hconj, hz⟩ | ⟨b, z, k, hk⟩
  · exact (hxφ (M.sphericalHeckeFunction_vanish_of_conj hφ ⟨_, hd⟩ hconj hz)).elim
  · refine ⟨b, M.κ p, ⟨p, rfl⟩, M.κ (k * q), ⟨k * q, rfl⟩, z, ?_⟩
    rw [map_mul]
    calc g = M.κ p * x * M.κ q := by dsimp [x]; group
      _ = _ := by rw [hk]; group

theorem t_add_const (b : Fin (m + 1) → ℤ) (l : ℤ) :
    M.t (ofAdd (b + fun _ => l)) = M.t (ofAdd b) * M.ζ (M.tC ^ l) := by
  have hconst : (ofAdd (1 : Fin (m + 1) → ℤ)) ^ l = ofAdd (fun _ => l) := by
    apply toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd]
    funext i
    simp
  rw [map_zpow, M.ζ_tC, ← map_zpow, hconst, ← map_mul]
  rfl

/-- A lattice lift belongs to the cell whose representative is obtained by sorting the
exponents and subtracting the last exponent. -/
theorem exists_dominant_sphericalCell_t (b : Multiplicative (Fin (m + 1) → ℤ)) :
    ∃ d : SphericalDominantExponents m, M.t b ∈ sphericalCell M.κ.range M.ζ (M.t (ofAdd d.val)) := by
  classical
  let w := Tuple.sort (fun i => -(toAdd b i))
  let a := toAdd b ∘ w
  have ha : Antitone a := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -(toAdd b i)) hij
    simpa [a, w, Function.comp_def] using h
  let l := a (Fin.last m)
  let d : Fin (m + 1) → ℤ := a - fun _ => l
  refine ⟨⟨d, fun i j hij => sub_le_sub_right (ha hij) l, sub_self l⟩, ?_⟩
  have hw := permutation_mem_integralSubgroup (v := v) w
  let p : integralSubgroup v.integer m := ⟨_, hw⟩
  have hperm : (M.κ p)⁻¹ * M.t b * M.κ p = M.t (ofAdd a) := M.perm_conj_t w hw b
  have had : a = d + fun _ => l := (sub_add_cancel _ _).symm
  have htorus : M.t (ofAdd a) = M.t (ofAdd d) * M.ζ (M.tC ^ l) := by
    rw [← M.t_add_const, ← had]
  refine ⟨M.κ p, ⟨p, rfl⟩, (M.κ p)⁻¹, inv_mem ⟨p, rfl⟩, M.tC ^ l, ?_⟩
  change M.t b = M.κ p * M.t (ofAdd d) * M.ζ (M.tC ^ l) * (M.κ p)⁻¹
  rw [mul_assoc (M.κ p), ← htorus, ← hperm]
  group

/-- Only the normalized dominant lattice cells are needed to cover the support. -/
theorem exists_dominant_sphericalCell {φ : E → ℂ}
    (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ) {g : E} (hg : φ g ≠ 0) :
    ∃ d : SphericalDominantExponents m, g ∈ sphericalCell M.κ.range M.ζ (M.t (ofAdd d.val)) := by
  obtain ⟨b, hb⟩ := M.exists_sphericalCell_t hφ hg
  obtain ⟨d, hd⟩ := M.exists_dominant_sphericalCell_t b
  exact ⟨d, sphericalCell_subset_of_mem _ M.commute_ζ hd hb⟩

/-- Cartan uniqueness after projection separates the normalized dominant cells. A central
correction adds a constant to the ordinary exponents, which is zero at the last coordinate. -/
theorem dominant_sphericalCell_unique {b d : SphericalDominantExponents m} {g : E}
    (hb : g ∈ sphericalCell M.κ.range M.ζ (M.t (ofAdd b.val)))
    (hd : g ∈ sphericalCell M.κ.range M.ζ (M.t (ofAdd d.val))) : b = d := by
  have hm := sphericalCell_subset_of_mem _ M.commute_ζ hd
    (sphericalCell_symm _ M.commute_ζ hb)
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, c, he⟩ := hm
  obtain ⟨a, ha⟩ := M.proj_ζ c
  obtain ⟨l, u, hu, rfl⟩ := exists_zpow_mul_unit M.hϖ a
  have hproj := congrArg M.proj he
  simp only [map_mul, M.proj_t, M.proj_κ, toAdd_ofAdd, ha] at hproj
  let f : Fin (m + 1) → ℤ := fun _ => l
  let D := diagonalUnits (fun _ : Fin (m + 1) => u)
  have hD : D ∈ integralSubgroup v.integer m := diagonalUnits_mem v _ fun _ => hu
  have hs : scalar (n := m + 1) (M.ϖ ^ l) = torus M.ϖ f :=
    (diagonalUnits_const_eq_scalar _).symm
  have hproj' : torus M.ϖ (M.n • b.val) =
      p.val * torus M.ϖ (M.n • d.val + f) * (D * q.val) := by
    rw [hproj, hs, ← diagonalUnits_const_eq_scalar u, torus_add]
    change p.val * torus M.ϖ (M.n • d.val) * (torus M.ϖ f * D) * q.val = _
    group
  have hanti (y : SphericalDominantExponents m) : Antitone (M.n • y.val) :=
    fun i j hij => nsmul_le_nsmul_right (y.2.1 hij) _
  have hanti' : Antitone (M.n • d.val + f) :=
    fun i j hij => add_le_add_left (hanti d hij) l
  have heq := GeneralLinear.Cartan.exponent_unique M.hϖ (hanti b) hanti'
    (one_mem _) (one_mem _) p.2 (mul_mem hD q.2)
    (by simpa only [one_mul, mul_one] using hproj')
  have hl := congrFun heq (Fin.last m)
  simp only [Pi.add_apply, Pi.smul_apply, b.2.2, d.2.2, smul_zero, zero_add, f] at hl
  apply Subtype.ext
  funext i
  have hh := congrFun heq i
  simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, f, ← hl, add_zero] at hh
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr M.n_ne_zero) hh

/-- The lattice coset functions with specified values at the normalized representatives. -/
def sphericalCartanFunction (a : SphericalDominantExponents m → ℂ)
    (b : SphericalDominantExponents m) : E → ℂ :=
  (M.sphericalCosetFunction_exists_t (ofAdd b.val) (a b)).choose

theorem isSphericalCosetFunction_sphericalCartanFunction (a : SphericalDominantExponents m → ℂ)
    (b : SphericalDominantExponents m) :
    IsSphericalCosetFunction M.κ.range M.ζ M.χ (M.t (ofAdd b.val)) (a b)
      (M.sphericalCartanFunction a b) :=
  (M.sphericalCosetFunction_exists_t (ofAdd b.val) (a b)).choose_spec

theorem linearIndependent_sphericalCartanFunction (a : SphericalDominantExponents m → ℂ)
    (ha : ∀ b, a b ≠ 0) : LinearIndependent ℂ (M.sphericalCartanFunction a) :=
  sphericalCosetFunction_linearIndependent (hf := M.isSphericalCosetFunction_sphericalCartanFunction a)
    (hsep := by intro b d g hb hd; exact M.dominant_sphericalCell_unique hb hd) ha

theorem span_sphericalCartanFunction (a : SphericalDominantExponents m → ℂ) (ha : ∀ b, a b ≠ 0) :
    Submodule.span ℂ (Set.range (M.sphericalCartanFunction a)) =
      sphericalHeckeSubmodule M.κ.range M.ζ M.χ :=
  sphericalCosetFunction_span (hz := M.commute_ζ)
    (hf := M.isSphericalCosetFunction_sphericalCartanFunction a)
    (hsep := by intro b d g hb hd; exact M.dominant_sphericalCell_unique hb hd) ha
    (fun _ hφ _ hg => M.exists_dominant_sphericalCell hφ hg)

end CoverSphericalModel

end Langlands.KazhdanPatterson
