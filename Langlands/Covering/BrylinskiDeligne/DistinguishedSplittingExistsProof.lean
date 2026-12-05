import Langlands.Covering.BrylinskiDeligne.DistinguishedSplitting
import Langlands.Covering.BrylinskiDeligne.SplittingFunctionBijectiveProof
import Langlands.KTheory.HilbertNormResidueMilnorK2
import Langlands.KTheory.MilnorK2Laws
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.FreeModule.PID
import Langlands.Representation.Shahidi.OpenCellGeometry

/-! # Existence of distinguished splittings (Gan–Gao, Theorem 6.6 (i))

This module proves `DistinguishedSplittingExistsStatement`: over a `p`-adic field, for a bisector
datum `(D, η)` with fair bisector whose `η_n` extends to the cocharacter lattice `Y`, the
fundamental extension built from the complex Hilbert pairing has a splitting family whose
splitting function is distinguished.

A distinguished splitting function is constructed explicitly. A Smith normal form basis of
`Y_{Q,n}` adapted to `J = n Y + Y^sc_{Q,n}` gives one function per basis coordinate, obtained from
the divisibility of `ℂˣ`, and a strictly lower triangular correction term accounts for the
bisector. The function is then twisted by an extension `ψ` of `η_n`, and the splitting family is
recovered from it through `splittingFunctionBijective`. The paired Markdown file describes the
argument and its sources. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology

namespace Langlands.Covering.BrylinskiDeligne

namespace DistinguishedSplittingExists

section Twisted

variable {A Z : Type*} [CommGroup A] [CommGroup Z]

/-- The central extension of `A` by `Z` defined by a bimultiplicative cocycle `c`: pairs `(z, a)`
with `(z, a) (z', a') = (z z' c(a, a'), a a')`. -/
@[ext] structure TwistedProd (c : A →* A →* Z) where
  /-- The coordinate in `Z`. -/
  fst : Z
  /-- The coordinate in `A`. -/
  snd : A

namespace TwistedProd

variable {c : A →* A →* Z}

instance : Group (TwistedProd c) where
  mul x y := ⟨x.fst * y.fst * c x.snd y.snd, x.snd * y.snd⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.fst⁻¹ * c x.snd x.snd, x.snd⁻¹⟩
  mul_assoc x y w := by
    ext
    · change x.fst * y.fst * c x.snd y.snd * w.fst * c (x.snd * y.snd) w.snd =
        x.fst * (y.fst * w.fst * c y.snd w.snd) * c x.snd (y.snd * w.snd)
      simp only [map_mul, MonoidHom.mul_apply]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · exact mul_assoc x.snd y.snd w.snd
  one_mul x := by
    ext
    · change 1 * x.fst * c 1 x.snd = x.fst
      simp
    · exact one_mul x.snd
  mul_one x := by
    ext
    · change x.fst * 1 * c x.snd 1 = x.fst
      simp
    · exact mul_one x.snd
  inv_mul_cancel x := by
    ext
    · change x.fst⁻¹ * c x.snd x.snd * x.fst * c x.snd⁻¹ x.snd = 1
      simp only [map_inv, MonoidHom.inv_apply]
      rw [mul_right_comm, mul_inv_cancel_right, inv_mul_cancel]
    · exact inv_mul_cancel x.snd

theorem mul_fst (x y : TwistedProd c) : (x * y).fst = x.fst * y.fst * c x.snd y.snd :=
  rfl

theorem mul_snd (x y : TwistedProd c) : (x * y).snd = x.snd * y.snd :=
  rfl

/-- For a symmetric cocycle the extension is commutative. -/
theorem mul_comm' (hc : ∀ a b, c a b = c b a) (x y : TwistedProd c) : x * y = y * x := by
  ext
  · rw [mul_fst, mul_fst, hc, mul_comm x.fst]
  · exact mul_comm x.snd y.snd

end TwistedProd

/-- A symmetric bimultiplicative cocycle with values in a divisible abelian group is the
coboundary of a function that is trivial on a prescribed subgroup on which the cocycle vanishes:
the central extension of `A` by `Z` defined by the cocycle is abelian, and the identity of `Z`,
extended trivially over the subgroup, extends to a character because `Z` is an injective
`ℤ`-module. -/
theorem exists_twisted_character
    (hZ : ∀ k : ℤ, k ≠ 0 → Function.Surjective fun z : Z => z ^ k)
    (c : A →* A →* Z) (hc : ∀ a b, c a b = c b a) (K : Subgroup A)
    (hK : ∀ k ∈ K, ∀ b, c k b = 1) :
    ∃ φ : A → Z, (∀ a b, φ a * φ b = φ (a * b) * c a b) ∧ ∀ k ∈ K, φ k = 1 := by
  let _ : CommGroup (TwistedProd c) :=
    { (inferInstance : Group (TwistedProd c)) with mul_comm := TwistedProd.mul_comm' hc }
  let S : Subgroup (TwistedProd c) :=
    { carrier := {x | x.snd ∈ K}
      mul_mem' := fun hx hy => K.mul_mem hx hy
      one_mem' := K.one_mem
      inv_mem' := fun hx => K.inv_mem hx }
  let f : S →* Z :=
    { toFun := fun x => x.1.fst
      map_one' := rfl
      map_mul' := fun x y => by
        change x.1.fst * y.1.fst * c x.1.snd y.1.snd = x.1.fst * y.1.fst
        rw [hK _ x.2, mul_one] }
  let _ : DivisibleBy (Additive Z) ℤ := divisibleByOfSMulRightSurj (Additive Z) ℤ
    fun {k} hk z => by
      obtain ⟨w, hw⟩ := hZ k hk z.toMul
      exact ⟨Additive.ofMul w, congrArg Additive.ofMul hw⟩
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive Z)).extension_property_addMonoidHom
    (MonoidHom.toAdditive S.subtype) Subtype.val_injective (MonoidHom.toAdditive f)
  let Φ : TwistedProd c →* Z := MonoidHom.toAdditive.symm g
  have hΦ : ∀ x : S, Φ x.1 = x.1.fst := fun x =>
    congrArg Additive.toMul (DFunLike.congr_fun hg (Additive.ofMul x))
  refine ⟨fun a => Φ ⟨1, a⟩, fun a b => ?_, fun k hk => hΦ ⟨⟨1, k⟩, hk⟩⟩
  have hsplit : (⟨1, a⟩ * ⟨1, b⟩ : TwistedProd c) = ⟨c a b, 1⟩ * ⟨1, a * b⟩ := by
    ext
    · change 1 * 1 * c a b = c a b * 1 * c 1 (a * b)
      simp
    · exact (one_mul (a * b)).symm
  rw [← map_mul, hsplit, map_mul, hΦ ⟨⟨c a b, 1⟩, K.one_mem⟩, mul_comm]

/-- The multiplicative group of the complex numbers is divisible. -/
theorem complex_units_zpow_surjective (k : ℤ) (hk : k ≠ 0) :
    Function.Surjective fun z : ℂˣ => z ^ k := by
  intro z
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Int.natAbs_pos.mpr hk)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_pos.mpr hk).ne'] at hw
    exact z.ne_zero hw.symm
  have hpow : Units.mk0 w hw0 ^ k.natAbs = z := Units.ext (by simpa using hw)
  rcases Int.natAbs_eq k with hk' | hk'
  · exact ⟨Units.mk0 w hw0, by simp only; rw [hk', zpow_natCast, hpow]⟩
  · exact ⟨(Units.mk0 w hw0)⁻¹, by simp only; rw [hk', zpow_neg, zpow_natCast, inv_pow, inv_inv,
      hpow]⟩

end Twisted

section Lattice

open Module

/-- An element of order dividing `a` and `b` has order dividing every element of the ideal
`(a, b)`. -/
theorem zpow_eq_one_of_mem_span_pair {G : Type*} [Group G] {s : G} {a b : ℤ}
    (ha : s ^ a = 1) (hb : s ^ b = 1) {k : ℤ} (hk : k ∈ Ideal.span {a, b}) : s ^ k = 1 := by
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.mp hk
  rw [zpow_add, mul_comm x a, mul_comm y b, zpow_mul, zpow_mul, ha, hb, one_zpow, one_zpow,
    one_mul]

variable {M ι : Type*} [AddCommGroup M]

/-- A bilinear form whose values on pairs of basis vectors lie in an ideal takes all its values
in that ideal. -/
theorem bilinForm_mem_of_basis (e : Basis ι ℤ M) (I : Ideal ℤ) (R : LinearMap.BilinForm ℤ M)
    (hR : ∀ i j, R (e i) (e j) ∈ I) (x y : M) : R x y ∈ I := by
  have hzero : R.compr₂ I.mkQ = 0 := LinearMap.ext_basis e e fun i j =>
    (Submodule.Quotient.mk_eq_zero I).mpr (hR i j)
  exact (Submodule.Quotient.mk_eq_zero I).mp (LinearMap.congr_fun₂ hzero x y)

variable [DecidableEq ι]

/-- The diagonal bilinear form `Δ(x, y) = ∑ᵢ xᵢ yᵢ wᵢ` in the coordinates of a basis. -/
def diagonalForm (e : Basis ι ℤ M) (w : ι → ℤ) : LinearMap.BilinForm ℤ M :=
  e.constr ℤ fun i => e.constr ℤ fun j => if i = j then w i else 0

theorem diagonalForm_apply_basis (e : Basis ι ℤ M) (w : ι → ℤ) (i j : ι) :
    diagonalForm e w (e i) (e j) = if i = j then w i else 0 := by
  simp [diagonalForm]

theorem diagonalForm_apply [Fintype ι] (e : Basis ι ℤ M) (w : ι → ℤ) (x y : M) :
    diagonalForm e w x y = ∑ i, e.repr x i * e.repr y i * w i := by
  simp [diagonalForm, Basis.constr_apply_fintype, mul_assoc]

/-- Membership of a multiple of `n` in the ideal `(2, n)`. -/
theorem mem_span_two_of_dvd {n k : ℤ} (hk : n ∣ k) : k ∈ Ideal.span {(2 : ℤ), n} := by
  obtain ⟨m, rfl⟩ := hk
  exact Ideal.mem_span_pair.mpr ⟨0, m, by ring⟩

/-- Membership of an even integer in the ideal `(2, n)`. -/
theorem mem_span_two_of_even {n k : ℤ} (hk : Even k) : k ∈ Ideal.span {(2 : ℤ), n} := by
  obtain ⟨m, rfl⟩ := hk
  exact Ideal.mem_span_pair.mpr ⟨m, 0, by ring⟩

theorem monoidHom_zpow_apply_apply {A : Type*} [CommGroup A] (h : A →* A →* ℂˣ) (k : ℤ)
    (a b : A) : (h ^ k) a b = h a b ^ k :=
  rfl

/-- The lattice construction behind Gan–Gao, Proposition 6.5 (ii), for a free lattice `M` with a
bilinear form `Dm`, a sublattice `J` in Smith normal form, and a skew-symmetric pairing `h` of
exponent `n` with `h(a, a) = h(t, a)`. Put `wᵢ = Dm(eᵢ, eᵢ)` and choose, for each basis
vector, a function `φᵢ` with coboundary `h ^ wᵢ` that is trivial on the `dᵢ`-th powers,
`dᵢ` being the elementary divisor of `J` at `eᵢ`. With `T` the strictly lower triangular part
of `Dm`, the function `χ₀(a, y) = ∏ᵢ φᵢ(a ^ yᵢ) · h(t, a) ^ T(y, y)` satisfies the twisted
additivity and multiplicativity laws, and is trivial on `J`. -/
theorem exists_lattice_function {A : Type*} [CommGroup A] (h : A →* A →* ℂˣ) (t : A) (n : ℕ)
    (h_swap : ∀ a b, h a b * h b a = 1) (h_self : ∀ a, h a a = h t a)
    (h_pow : ∀ a b, h a b ^ n = 1) [Fintype ι] [LinearOrder ι] (Dm : LinearMap.BilinForm ℤ M)
    (hB : ∀ x y, (n : ℤ) ∣ Dm x y + Dm y x) {J : Submodule ℤ M} {r : ℕ}
    (snf : Basis.SmithNormalForm J ι r) (hQ : ∀ x ∈ J, (n : ℤ) ∣ Dm x x)
    (hD : ∀ x ∈ J, ∀ y ∈ J, Dm x y ∈ Ideal.span {(2 : ℤ), (n : ℤ)}) :
    ∃ χ₀ : A → M → ℂˣ,
      (∀ a y₁ y₂, χ₀ a y₁ * χ₀ a y₂ = χ₀ a (y₁ + y₂) * h t a ^ Dm y₁ y₂) ∧
      (∀ a b y, χ₀ a y * χ₀ b y = χ₀ (a * b) y * h a b ^ Dm y y) ∧
      ∀ a, ∀ x ∈ J, χ₀ a x = 1 := by
  obtain ⟨e, bN, f, c, hsnf⟩ := snf
  have hdvd_one : ∀ a b {k : ℤ}, (n : ℤ) ∣ k → h a b ^ k = 1 := by
    rintro a b k ⟨m, rfl⟩
    rw [zpow_mul, zpow_natCast, h_pow, one_zpow]
  have hs2 : ∀ a, h t a ^ (2 : ℤ) = 1 := fun a => by
    rw [← h_self, zpow_two]
    exact h_swap a a
  have hsI : ∀ a {k : ℤ}, k ∈ Ideal.span {(2 : ℤ), (n : ℤ)} → h t a ^ k = 1 := fun a _ hk =>
    zpow_eq_one_of_mem_span_pair (hs2 a) (by rw [zpow_natCast]; exact h_pow t a) hk
  let w : ι → ℤ := fun i => Dm (e i) (e i)
  let d : ι → ℤ := Function.extend f c 0
  have hdf : ∀ k, d (f k) = c k := fun k => f.injective.extend_apply _ _ k
  have hdJ : ∀ i, d i • e i ∈ J := by
    intro i
    by_cases hi : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [hdf, ← hsnf k]
      exact (bN k).2
    · rw [show d i = 0 from Function.extend_apply' _ _ _ hi, zero_smul]
      exact J.zero_mem
  have hw2 : ∀ i, (n : ℤ) ∣ 2 * w i := fun i => by
    simpa [w, two_mul] using hB (e i) (e i)
  have hdw : ∀ i, (n : ℤ) ∣ d i * w i := by
    intro i
    have h1 : (n : ℤ) ∣ d i * d i * w i := by
      simpa [w, mul_assoc] using hQ _ (hdJ i)
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self (d i)
    have heq : d i * w i = d i * d i * w i - m * (2 * w i) := by
      linear_combination (-(w i)) * hm
    rw [heq]
    exact dvd_sub h1 (dvd_mul_of_dvd_right (hw2 i) _)
  have hφ : ∀ i, ∃ φ : A → ℂˣ, (∀ a b, φ a * φ b = φ (a * b) * (h ^ w i) a b) ∧
      ∀ k ∈ (zpowGroupHom (d i) : A →* A).range, φ k = 1 := by
    intro i
    refine exists_twisted_character complex_units_zpow_surjective (h ^ w i) ?_ _ ?_
    · intro a b
      rw [monoidHom_zpow_apply_apply, monoidHom_zpow_apply_apply,
        eq_inv_of_mul_eq_one_right (h_swap a b), inv_zpow, eq_inv_iff_mul_eq_one, ← zpow_add,
        ← two_mul]
      exact hdvd_one a b (hw2 i)
    · rintro _ ⟨a, rfl⟩ b
      rw [monoidHom_zpow_apply_apply, zpowGroupHom_apply, map_zpow, MonoidHom.zpow_apply,
        ← zpow_mul]
      exact hdvd_one a b (hdw i)
  choose φ hφmul hφK using hφ
  let T := strictLowerBilinearForm e Dm
  let Δ := diagonalForm e w
  let χ₀ : A → M → ℂˣ := fun a y => (∏ i, φ i (a ^ e.repr y i)) * h t a ^ T y y
  have hb : ∀ a y₁ y₂, χ₀ a y₁ * χ₀ a y₂ = χ₀ a (y₁ + y₂) * h t a ^ Dm y₁ y₂ := by
    intro a y₁ y₂
    have hfac : ∀ i, φ i (a ^ e.repr y₁ i) * φ i (a ^ e.repr y₂ i) =
        φ i (a ^ e.repr (y₁ + y₂) i) * h t a ^ (e.repr y₁ i * e.repr y₂ i * w i) := by
      intro i
      rw [hφmul, ← zpow_add, map_add, Finsupp.add_apply, monoidHom_zpow_apply_apply, map_zpow h,
        MonoidHom.zpow_apply, map_zpow (h a), h_self, ← zpow_mul, ← zpow_mul]
      congr 2
      ring
    have hT : T (y₁ + y₂) (y₁ + y₂) = T y₁ y₁ + T y₁ y₂ + T y₂ y₁ + T y₂ y₂ := by
      simp only [map_add, LinearMap.add_apply]
      ring
    have hR : Dm y₁ y₂ + T y₁ y₂ + T y₂ y₁ - Δ y₁ y₂ ∈ Ideal.span {(2 : ℤ), (n : ℤ)} := by
      have hmem := bilinForm_mem_of_basis e (Ideal.span {(2 : ℤ), (n : ℤ)}) (Dm + T + T.flip - Δ)
        ?_ y₁ y₂
      · simpa using hmem
      · intro i j
        show Dm (e i) (e j) + T (e i) (e j) + T (e j) (e i) - Δ (e i) (e j) ∈ _
        simp only [T, Δ, strictLowerBilinearForm_apply_basis, diagonalForm_apply_basis]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.not_gt, hij, hij.ne, ite_false, ite_true, add_zero, sub_zero]
          exact mem_span_two_of_dvd (hB (e i) (e j))
        · simp [w]
        · simp only [hji.not_gt, hji, hji.ne', ite_false, ite_true, add_zero, sub_zero]
          exact mem_span_two_of_even ⟨_, rfl⟩
    have hsD : h t a ^ Dm y₁ y₂ = h t a ^ (Δ y₁ y₂ - T y₁ y₂ - T y₂ y₁) := by
      rw [← mul_inv_eq_one, ← zpow_sub]
      convert hsI a hR using 2
      ring
    have hΔ : Δ y₁ y₂ = ∑ i, e.repr y₁ i * e.repr y₂ i * w i := diagonalForm_apply e w y₁ y₂
    calc χ₀ a y₁ * χ₀ a y₂
        = (∏ i, (φ i (a ^ e.repr y₁ i) * φ i (a ^ e.repr y₂ i))) *
            h t a ^ (T y₁ y₁ + T y₂ y₂) := by
          rw [Finset.prod_mul_distrib, zpow_add]
          exact mul_mul_mul_comm _ _ _ _
      _ = (∏ i, φ i (a ^ e.repr (y₁ + y₂) i)) * h t a ^ (Δ y₁ y₂ + (T y₁ y₁ + T y₂ y₂)) := by
          rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib,
            ← Langlands.Shahidi.OpenCell.zpow_finset_sum, ← hΔ, mul_assoc, ← zpow_add]
      _ = χ₀ a (y₁ + y₂) * h t a ^ Dm y₁ y₂ := by
          rw [hsD, mul_assoc, ← zpow_add, hT]
          congr 2
          ring
  have hc : ∀ a b y, χ₀ a y * χ₀ b y = χ₀ (a * b) y * h a b ^ Dm y y := by
    intro a b y
    have hfac : ∀ i, φ i (a ^ e.repr y i) * φ i (b ^ e.repr y i) =
        φ i ((a * b) ^ e.repr y i) * h a b ^ (e.repr y i * e.repr y i * w i) := by
      intro i
      rw [hφmul, ← mul_zpow, monoidHom_zpow_apply_apply, map_zpow h, MonoidHom.zpow_apply,
        map_zpow (h a), ← zpow_mul, ← zpow_mul]
      congr 2
      ring
    have hP : Dm y y - Δ y y ∈ Ideal.span {(n : ℤ)} := by
      have hmem := bilinForm_mem_of_basis e (Ideal.span {(n : ℤ)}) (Dm - T + T.flip - Δ) ?_ y y
      · simpa using hmem
      · intro i j
        show Dm (e i) (e j) - T (e i) (e j) + T (e j) (e i) - Δ (e i) (e j) ∈ _
        simp only [T, Δ, strictLowerBilinearForm_apply_basis, diagonalForm_apply_basis]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.not_gt, hij, hij.ne, ite_false, ite_true, sub_zero]
          exact Ideal.mem_span_singleton.mpr (hB (e i) (e j))
        · simp [w]
        · simp [hji.not_gt, hji, hji.ne']
    have hsD : h a b ^ Dm y y = h a b ^ Δ y y := by
      rw [← mul_inv_eq_one, ← zpow_sub]
      exact hdvd_one a b (Ideal.mem_span_singleton.mp hP)
    have hΔ : Δ y y = ∑ i, e.repr y i * e.repr y i * w i := diagonalForm_apply e w y y
    calc χ₀ a y * χ₀ b y
        = (∏ i, (φ i (a ^ e.repr y i) * φ i (b ^ e.repr y i))) * h t (a * b) ^ T y y := by
          rw [Finset.prod_mul_distrib, map_mul, mul_zpow]
          exact mul_mul_mul_comm _ _ _ _
      _ = χ₀ (a * b) y * h a b ^ Dm y y := by
          rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib,
            ← Langlands.Shahidi.OpenCell.zpow_finset_sum, ← hΔ, hsD, mul_right_comm]
  refine ⟨χ₀, hb, hc, fun a => ?_⟩
  have hgen : ∀ k, χ₀ a (bN k) = 1 := by
    intro k
    have hT0 : T (bN k) (bN k) = 0 := by
      rw [hsnf k]
      simp [T, strictLowerBilinearForm_apply_basis]
    simp only [χ₀, hT0, zpow_zero, mul_one]
    refine Finset.prod_eq_one fun i _ => hφK i _ ?_
    rw [hsnf k, map_smul, e.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with hki
    · subst hki
      exact ⟨a, by rw [zpowGroupHom_apply, hdf, smul_eq_mul, mul_one]⟩
    · rw [smul_zero, zpow_zero]
      exact Subgroup.one_mem _
  have hadd : ∀ x ∈ J, ∀ y ∈ J, χ₀ a (x + y) = χ₀ a x * χ₀ a y := by
    intro x hx y hy
    rw [hb, hsI a (hD x hx y hy), mul_one]
  let g : J →+ Additive ℂˣ := AddMonoidHom.mk' (fun x => Additive.ofMul (χ₀ a x)) fun x y => by
    change Additive.ofMul (χ₀ a ((x : M) + y)) = Additive.ofMul (χ₀ a x * χ₀ a y)
    rw [hadd _ x.2 _ y.2]
  have hg : g.toIntLinearMap = 0 := bN.ext fun k => by
    change Additive.ofMul (χ₀ a (bN k)) = Additive.ofMul 1
    rw [hgen]
  intro x hx
  exact congrArg Additive.toMul (LinearMap.congr_fun hg ⟨x, hx⟩)

/-- Every integer lies in the ideal `(2, n)` when `n` is odd. -/
theorem mem_span_two_of_odd {n : ℤ} (hn : Odd n) (k : ℤ) : k ∈ Ideal.span {(2 : ℤ), n} := by
  obtain ⟨m, rfl⟩ := hn
  exact Ideal.mem_span_pair.mpr ⟨-(k * m), k, by ring⟩

end Lattice

section Bisector

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)
    (n : ℕ) [NeZero n]

variable (Q) in
/-- The sublattice `n Y + Y^sc_{Q,n}` of `Y_{Q,n}`, spanned by the elements `n y` for `y ∈ Y`
and the modified simple coroots `α_{Q,n}^∨`. -/
def distinguishedSublattice : Submodule ℤ (congruenceLattice (polarization Q.form) n) :=
  Submodule.span ℤ ({x | ∃ y : cocharacterLattice p.torus,
      (x : cocharacterLattice p.torus) = (n : ℤ) • y} ∪ Set.range (modifiedSimpleCoroot Q n))

omit [NeZero n] in
/-- On `Y_{Q,n}` the symmetrization of the bisector is divisible by `n`, since it is the
polarization of `Q`. -/
theorem dvd_form_add_form (x y : congruenceLattice (polarization Q.form) n) :
    (n : ℤ) ∣ δ.bisector.form (x : cocharacterLattice p.torus) y +
      δ.bisector.form (y : cocharacterLattice p.torus) x := by
  have hx : (n : ℤ) ∣ polarization Q.form (x : cocharacterLattice p.torus) y :=
    x.property (y : cocharacterLattice p.torus)
  have he := congrArg (fun B : LinearMap.BilinForm ℤ (cocharacterLattice p.torus) =>
    B (x : cocharacterLattice p.torus) (y : cocharacterLattice p.torus))
    δ.bisector.polarization_eq
  simp only [LinearMap.add_apply] at he
  rwa [he] at hx

/-- The scale `n_α` of a simple coroot satisfies `n ∣ n_α Q(α^∨)`. -/
theorem dvd_modifiedCorootScale_mul (i : p.base.support) :
    (n : ℤ) ∣ (modifiedCorootScale Q n i : ℤ) * Q.form (p.rootDatum.coroot i) :=
  (Dual.degree_dvd_mul_coroot_value_iff p.rootDatum Q.form (n : ℤ)
    (Int.natCast_pos.mpr (Nat.pos_of_neZero n)) i _).mpr (by rw [modifiedCorootScale_cast])

theorem coe_modifiedSimpleCoroot_eq (i : p.base.support) :
    ((modifiedSimpleCoroot Q n i : congruenceLattice (polarization Q.form) n) :
      cocharacterLattice p.torus) =
      (modifiedCorootScale Q n i : ℤ) • p.rootDatum.coroot i := by
  rw [coe_modifiedCoroot, natCast_zsmul]

/-- On `n Y + Y^sc_{Q,n}` the quadratic form `Q(x) = D(x, x)` is divisible by `n`. -/
theorem dvd_form_self_of_mem (x : congruenceLattice (polarization Q.form) n)
    (hx : x ∈ distinguishedSublattice Q n) :
    (n : ℤ) ∣ δ.bisector.form (x : cocharacterLattice p.torus) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy⟩ | ⟨i, rfl⟩
    · have he : δ.bisector.form (x : cocharacterLattice p.torus) x =
          (n : ℤ) * ((n : ℤ) * δ.bisector.form y y) := by
        rw [hy]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [he]
      exact dvd_mul_right _ _
    · have he : δ.bisector.form ((modifiedSimpleCoroot Q n i :
            congruenceLattice (polarization Q.form) n) : cocharacterLattice p.torus)
            (modifiedSimpleCoroot Q n i : congruenceLattice (polarization Q.form) n) =
          (modifiedCorootScale Q n i : ℤ) *
            ((modifiedCorootScale Q n i : ℤ) * Q.form (p.rootDatum.coroot i)) := by
        rw [coe_modifiedSimpleCoroot_eq]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, δ.bisector.diagonal]
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_modifiedCorootScale_mul n i) _
  | zero => simp
  | add x y _ _ hx hy =>
    have he : δ.bisector.form ((x + y : congruenceLattice (polarization Q.form) n) :
          cocharacterLattice p.torus) (x + y : congruenceLattice (polarization Q.form) n) =
        δ.bisector.form (x : cocharacterLattice p.torus) x +
          δ.bisector.form (y : cocharacterLattice p.torus) y +
          (δ.bisector.form (x : cocharacterLattice p.torus) y +
            δ.bisector.form (y : cocharacterLattice p.torus) x) := by
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
      ring
    rw [he]
    exact dvd_add (dvd_add hx hy) (dvd_form_add_form δ n x y)
  | smul c x _ hx =>
    have he : δ.bisector.form ((c • x : congruenceLattice (polarization Q.form) n) :
          cocharacterLattice p.torus) (c • x : congruenceLattice (polarization Q.form) n) =
        c * (c * δ.bisector.form (x : cocharacterLattice p.torus) x) := by
      simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _

/-- For a fair bisector, the pairings of an element of `n Y + Y^sc_{Q,n}` with any `y ∈ Y`, in
either order, lie in the ideal `(2, n)`. -/
theorem form_mem_span_two_of_mem (hfair : δ.bisector.IsFair p)
    (x : congruenceLattice (polarization Q.form) n) (hx : x ∈ distinguishedSublattice Q n)
    (y : cocharacterLattice p.torus) :
    δ.bisector.form (x : cocharacterLattice p.torus) y ∈ Ideal.span {(2 : ℤ), (n : ℤ)} ∧
      δ.bisector.form y (x : cocharacterLattice p.torus) ∈ Ideal.span {(2 : ℤ), (n : ℤ)} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, hz⟩ | ⟨i, rfl⟩
    · rw [hz]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact ⟨mem_span_two_of_dvd (dvd_mul_right _ _), mem_span_two_of_dvd (dvd_mul_right _ _)⟩
    · rw [coe_modifiedSimpleCoroot_eq]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases Int.even_or_odd (modifiedCorootScale Q n i : ℤ) with hs | hs
      · exact ⟨mem_span_two_of_even (hs.mul_right _), mem_span_two_of_even (hs.mul_right _)⟩
      rcases Int.even_or_odd (Q.form (p.rootDatum.coroot i)) with hq | hq
      · obtain ⟨h1, h2⟩ := hfair i hq y
        exact ⟨mem_span_two_of_even (h1.mul_left _), mem_span_two_of_even (h2.mul_left _)⟩
      · have hn : Odd (n : ℤ) := by
          rcases Int.even_or_odd (n : ℤ) with he | ho
          · exfalso
            have hev : Even ((modifiedCorootScale Q n i : ℤ) * Q.form (p.rootDatum.coroot i)) :=
              even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans
                (dvd_modifiedCorootScale_mul n i))
            exact Int.not_even_iff_odd.mpr (hs.mul hq) hev
          · exact ho
        exact ⟨mem_span_two_of_odd hn _, mem_span_two_of_odd hn _⟩
  | zero => simp
  | add x x' _ _ hx hx' =>
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    exact ⟨Ideal.add_mem _ hx.1 hx'.1, Ideal.add_mem _ hx.2 hx'.2⟩
  | smul c x _ hx =>
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨Ideal.mul_mem_left _ c hx.1, Ideal.mul_mem_left _ c hx.2⟩

omit [NeZero n] in
/-- Every value of a pairing on `Fˣ/Fˣⁿ` has order dividing `n`. -/
theorem pairing_pow_eq_one (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ)
    (a b : UnitsModPow F n) : h a b ^ n = 1 := by
  rw [← MonoidHom.pow_apply, ← map_pow, UnitsModPow.pow_eq_one, map_one, MonoidHom.one_apply]

/-- For a skew-symmetric pairing `h` on `Fˣ/Fˣⁿ` with `h(a, a) = h(-1, a)`, a fair bisector datum
whose `η_n` extends to `Y` has a distinguished splitting function (Gan–Gao, Proposition 6.5 (ii)
and Theorem 6.6 (i)). -/
theorem exists_isDistinguished_splittingFunction
    (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ) (h_swap : ∀ a b, h a b * h b a = 1)
    (h_self : ∀ a, h a a = h (QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ)) a)
    (hfair : δ.bisector.IsFair p) (hη : δ.EtaExtends n) :
    ∃ χ : SplittingFunction δ n h, χ.IsDistinguished := by
  classical
  obtain ⟨ψ, hψ⟩ := hη
  let := p.isSplitTorus.finite_cocharacterLattice
  let := p.isSplitTorus.torsionFree_cocharacterLattice
  have : Module.Free ℤ (cocharacterLattice p.torus) := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ (congruenceLattice (polarization Q.form) n) := congruenceLattice_free _ n
  have : Module.Finite ℤ (congruenceLattice (polarization Q.form) n) :=
    congruenceLattice_finite _ n
  let Dm : LinearMap.BilinForm ℤ (congruenceLattice (polarization Q.form) n) :=
    δ.bisector.form.compl₁₂ (congruenceLattice (polarization Q.form) n).subtype
      (congruenceLattice (polarization Q.form) n).subtype
  obtain ⟨χ₀, hb, hc, hJ⟩ := exists_lattice_function h
    (QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ)) n h_swap h_self (pairing_pow_eq_one n h) Dm
    (fun x y => dvd_form_add_form δ n x y)
    (Submodule.smithNormalForm (Module.finBasis ℤ (congruenceLattice (polarization Q.form) n))
      (distinguishedSublattice Q n)).2
    (fun x hx => dvd_form_self_of_mem δ n x hx)
    (fun x hx y _ => (form_mem_span_two_of_mem δ n hfair x hx y).1)
  refine ⟨{ toFun := fun a y =>
      (h (ψ (Multiplicative.ofAdd (y : cocharacterLattice p.torus))) a)⁻¹ * χ₀ a y
            map_add' := ?_, map_mul' := ?_, map_modifiedSimpleCoroot' := ?_ }, ?_⟩
  · intro a y₁ y₂
    have hψ' : h (ψ (Multiplicative.ofAdd
          ((y₁ + y₂ : congruenceLattice (polarization Q.form) n) : cocharacterLattice p.torus))) a =
        h (ψ (Multiplicative.ofAdd (y₁ : cocharacterLattice p.torus))) a *
          h (ψ (Multiplicative.ofAdd (y₂ : cocharacterLattice p.torus))) a := by
      rw [Submodule.coe_add, ofAdd_add, map_mul, map_mul, MonoidHom.mul_apply]
    rw [hψ', mul_inv, mul_mul_mul_comm, hb]
    exact (mul_assoc _ _ _).symm
  · intro a b y
    rw [map_mul (h (ψ (Multiplicative.ofAdd (y : cocharacterLattice p.torus)))) a b, mul_inv,
      mul_mul_mul_comm, hc, ← δ.bisector.diagonal]
    exact (mul_assoc _ _ _).symm
  · intro a i
    have hmem : modifiedSimpleCoroot Q n i ∈ distinguishedSublattice Q n :=
      Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    have hη := DFunLike.congr_fun hψ
      (Multiplicative.ofAdd (modifiedCorootScale Q n i • simpleCorootBasis p i))
    simp only [MonoidHom.comp_apply, corootLatticeHom_apply, toAdd_ofAdd, map_nsmul,
      corootLatticeInclusion_simpleCorootBasis] at hη
    change (h (ψ (Multiplicative.ofAdd ((modifiedSimpleCoroot Q n i :
        congruenceLattice (polarization Q.form) n) : cocharacterLattice p.torus))) a)⁻¹ *
      χ₀ a (modifiedSimpleCoroot Q n i) = _
    rw [hJ a _ hmem, mul_one, coe_modifiedCoroot, hη]
  · intro a y
    have hmem : (⟨(n : ℤ) • y, smul_mem_congruenceLattice _ n y⟩ :
        congruenceLattice (polarization Q.form) n) ∈ distinguishedSublattice Q n :=
      Submodule.subset_span (Or.inl ⟨y, rfl⟩)
    change (h (ψ (Multiplicative.ofAdd ((n : ℤ) • y))) a)⁻¹ * χ₀ a _ = 1
    rw [hJ a _ hmem, mul_one, ofAdd_zsmul, map_zpow, zpow_natCast, UnitsModPow.pow_eq_one,
      map_one, MonoidHom.one_apply, inv_one]

end Bisector

section Hilbert

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F.Carrier).Nonempty)
  (ε : rootsOfUnity n F.Carrier →* ℂˣ)

/-- The complex Hilbert pairing is skew-symmetric (Milnor, §11). -/
theorem complexHilbertPairing_mul_swap (a b : UnitsModPow F.Carrier n) :
    complexHilbertPairing F n hζ ε a b * complexHilbertPairing F n hζ ε b a = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [complexHilbertPairing_mk, complexHilbertPairing_mk, ← map_mul]
  have hs := (KTheory.hilbertNormResidueSteinbergSymbol hζ).mul_swap a b
  simp only [KTheory.hilbertNormResidueSteinbergSymbol_apply] at hs
  rw [hs, map_one]

/-- The complex Hilbert pairing satisfies `h(a, a) = h(-1, a)` (Milnor, §11). -/
theorem complexHilbertPairing_self (a : UnitsModPow F.Carrier n) :
    complexHilbertPairing F n hζ ε a a =
      complexHilbertPairing F n hζ ε (QuotientGroup.mk' (unitsPow F.Carrier n) (-1)) a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  rw [QuotientGroup.mk'_apply, complexHilbertPairing_mk, complexHilbertPairing_mk]
  congr 1
  let s := KTheory.hilbertNormResidueSteinbergSymbol hζ
  have h1 : s a (-1) * s a a = 1 := by
    rw [← s.map_mul_right, neg_one_mul]
    exact s.neg_self a
  have h2 : s a a = s (-1) a := by
    rw [s.swap a (-1)]
    exact eq_inv_of_mul_eq_one_right h1
  simpa [s] using h2

end Hilbert

/-- Gan–Gao, Theorem 6.6 (i), deduced from the bijectivity of the passage from splitting
families to splitting functions. -/
theorem distinguishedSplittingExists_of_bijective
    (hbij : SplittingFunctionBijectiveStatement.{u}) : DistinguishedSplittingExistsStatement.{u} := by
  intro p _ F G _ P Q δ n _ hζ ε hfair hη
  obtain ⟨χ, hχ⟩ := exists_isDistinguished_splittingFunction δ n (complexHilbertPairing F n hζ ε)
    (complexHilbertPairing_mul_swap F n hζ ε) (complexHilbertPairing_self F n hζ ε) hfair hη
  obtain ⟨χ', rfl⟩ := (hbij F.Carrier G P Q δ n (complexHilbertPairing F n hζ ε)).2 χ
  exact ⟨χ', hχ⟩

end DistinguishedSplittingExists

/-- Gan–Gao, Theorem 6.6 (i): over a `p`-adic field, the fundamental extension of a Brylinski–Deligne
cover with fair bisector and extendable `η_n` has a distinguished splitting family. -/
theorem distinguishedSplittingExists : DistinguishedSplittingExistsStatement.{u} :=
  DistinguishedSplittingExists.distinguishedSplittingExists_of_bijective splittingFunctionBijective

end Langlands.Covering.BrylinskiDeligne
