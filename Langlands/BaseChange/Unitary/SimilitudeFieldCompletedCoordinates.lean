import Langlands.BaseChange.Unitary.SimilitudeFieldCoefficients
import Langlands.BaseChange.Unitary.FrobeniusEtaleCycle
import Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90
import Langlands.BaseChange.Unitary.SimilitudeMultiplierNorm

/-! # Completed coordinates of the extended coefficients in the quadratic field case -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel Topology TensorProduct
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section FieldIdentities

variable {K : Type*} [Field K]

/-- The coefficients of `u` and `v` in the basis `1, β` (resp. `1, β'`) transform compatibly
under a ring automorphism exchanging `β` and `β'`. -/
theorem ringEquiv_pair_coeff (σ : K ≃+* K) (β β' x y : K) (hne : β' - β ≠ 0)
    (h₁ : σ β = β') (h₂ : σ β' = β) :
    (σ y * β' - σ x * β) / (β' - β) = σ ((x * β' - y * β) / (β' - β)) ∧
      (σ x - σ y) / (β' - β) = σ ((y - x) / (β' - β)) := by
  have hne' : β - β' ≠ 0 := sub_ne_zero.mpr fun h => hne (sub_eq_zero.mpr h.symm)
  constructor
  · rw [map_div₀, map_sub, map_sub, map_mul, map_mul, h₁, h₂, div_eq_div_iff hne hne']
    ring
  · rw [map_div₀, map_sub, map_sub, h₁, h₂, div_eq_div_iff hne hne']
    ring

/-- Solving `a + b β = u` and `a + b β' = v` for `a` and `b`. -/
theorem solve_pair (β β' u v : K) (hne : β' - β ≠ 0) :
    (u * β' - v * β) / (β' - β) + (v - u) / (β' - β) * β = u ∧
      (u * β' - v * β) / (β' - β) + (v - u) / (β' - β) * β' = v := by
  constructor
  · rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  · rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring

end FieldIdentities

section PairFrobenius

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Arithmetic Frobenius on pairs, followed by exchange of the two entries. -/
def pairFrobenius (p : FractionRing (Integers F) × FractionRing (Integers F)) :
    FractionRing (Integers F) × FractionRing (Integers F) :=
  (fractionArithmeticFrobenius F p.2, fractionArithmeticFrobenius F p.1)

theorem fractionArithmeticFrobenius_pow_succ_apply (m : ℕ) (x : FractionRing (Integers F)) :
    (fractionArithmeticFrobenius F ^ (m + 1)) x =
      (fractionArithmeticFrobenius F ^ m) (fractionArithmeticFrobenius F x) := by
  rw [pow_succ]
  rfl

/-- A function intertwining the exchanged Frobenius on pairs with Frobenius carries fixed
points of an iterate to fixed points of the corresponding power. -/
theorem fixed_of_pairFrobenius_iterate
    (g : FractionRing (Integers F) × FractionRing (Integers F) → FractionRing (Integers F))
    (hg : ∀ p, g (pairFrobenius F p) = fractionArithmeticFrobenius F (g p)) (m : ℕ)
    (p : FractionRing (Integers F) × FractionRing (Integers F))
    (hp : (pairFrobenius F)^[m] p = p) :
    (fractionArithmeticFrobenius F ^ m) (g p) = g p := by
  have h : ∀ m : ℕ, ∀ p, g ((pairFrobenius F)^[m] p) = (fractionArithmeticFrobenius F ^ m) (g p) := by
    intro m
    induction m with
    | zero => intro p; rfl
    | succ m ih =>
      intro p
      rw [Function.iterate_succ_apply, ih, hg, fractionArithmeticFrobenius_pow_succ_apply]
  rw [← h m p, hp]

end PairFrobenius

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

/-- A cyclic algebra of degree `d` with unramified étale coordinates has `k + 1` ring maps to
the completed field, with `(k + 1) f = d`, cycled by a power `σ ^ j` (with `j` prime to `d`) of
the generator, the last returning to Frobenius of the first. They are jointly injective and
every family of elements fixed by the `f`-th power of Frobenius is the family of coordinates
of one element. -/
theorem exists_completedCycleCoordinates (E : UnramifiedEtaleCoordinates F)
    {σ : E.L ≃ₐ[F] E.L} {d : ℕ} (h : IsCyclicAlgebra σ d) :
    ∃ (k f j : ℕ) (κ : Fin (k + 1) → E.L →+* FractionRing (Integers F)),
      (k + 1) * f = d ∧ j.Coprime d ∧
      (∀ r a, κ r (algebraMap F E.L a) = completedBaseFieldMap F a) ∧
      (∀ (r : Fin k) x, κ r.castSucc ((σ ^ j) x) = κ r.succ x) ∧
      (∀ x, κ (Fin.last k) ((σ ^ j) x) = fractionArithmeticFrobenius F (κ 0 x)) ∧
      (∀ x, (∀ r, κ r x = 0) → x = 0) ∧
      (∀ z : Fin (k + 1) → FractionRing (Integers F),
        (∀ r, (fractionArithmeticFrobenius F ^ f) (z r) = z r) → ∃ x, ∀ r, κ r x = z r) := by
  obtain ⟨i, k, f, j, cB, T, c, hdeg, hcop, hT, -, hshift, hwrap⟩ := E.exists_frobeniusCycle h
  refine ⟨k, f, j, fun r => T.fieldMap.comp ((Pi.evalRingHom _ r).comp c.toRingEquiv.toRingHom),
    hdeg, hcop, fun r a => ?_, fun r x => ?_, fun x => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · change T.fieldMap (c (algebraMap F E.L a) r) = completedBaseFieldMap F a
    rw [c.commutes]
    exact FrobeniusFieldEmbedding.fieldMap_algebraMap F T hT a
  · change T.fieldMap (c ((σ ^ j) x) r.castSucc) = T.fieldMap (c x r.succ)
    rw [hshift]
  · change T.fieldMap (c ((σ ^ j) x) (Fin.last k)) =
      fractionArithmeticFrobenius F (T.fieldMap (c x 0))
    rw [hwrap, T.map_frobenius]
    rfl
  · apply c.injective
    rw [map_zero]
    funext r
    exact (map_eq_zero_iff _ T.fieldMap.injective).mp (hx r)
  · have hmem (r : Fin (k + 1)) : z r ∈ Set.range T.fieldMap := by
      rw [← T.fixedField]
      exact hz r
    choose y hy using hmem
    refine ⟨c.symm y, fun r => ?_⟩
    change T.fieldMap (c (c.symm y) r) = z r
    rw [c.apply_symm_apply]
    exact hy r

end UnramifiedEtaleCoordinates

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Coordinates of the extended coefficient algebra in the fraction field of the completed
maximal unramified integers, in the case where the quadratic coefficient algebra is a field.
The `k + 1` coordinates are cycled by the `j`-th power of the coefficient action; after the
last coordinate the cycle returns to the first one composed with coefficient conjugation and
Frobenius. Together with their conjugates, the coordinates are jointly injective, and they
describe the pairs fixed by an iterate of the exchanged Frobenius. -/
structure FieldCompletedCoordinates (D : UnramifiedSimilitudeDatum F n) where
  k : ℕ
  f : ℕ
  j : ℕ
  degree_eq : (k + 1) * f = D.degree
  coprime : j.Coprime D.degree
  coord : Fin (k + 1) → D.upper.M →+* FractionRing (Integers F)
  coord_baseScalar (r : Fin (k + 1)) (a : F) :
    coord r (D.upper.scalar (algebraMap F D.extension.L a)) = completedBaseFieldMap F a
  coord_shift (r : Fin k) (y : D.upper.M) :
    coord r.castSucc ((D.coefficientAction ^ j) y) = coord r.succ y
  coord_wrap (y : D.upper.M) :
    coord (Fin.last k) ((D.coefficientAction ^ j) y) =
      fractionArithmeticFrobenius F (coord 0 (D.upper.unitary.coefficientConjugation y))
  eq_zero (y : D.upper.M) (h : ∀ r, coord r y = 0 ∧
    coord r (D.upper.unitary.coefficientConjugation y) = 0) : y = 0
  descent (u v : Fin (k + 1) → FractionRing (Integers F))
    (h : ∀ r, (pairFrobenius F)^[f] (u r, v r) = (u r, v r)) :
    ∃ y : D.upper.M, ∀ r, coord r y = u r ∧
      coord r (D.upper.unitary.coefficientConjugation y) = v r

section Construction

variable (D : UnramifiedSimilitudeDatum F n)

/-- Some base coefficient is not fixed by conjugation, since the base coefficients have
dimension two over the base field. -/
theorem exists_coefficientConjugation_ne :
    ∃ α : D.base.M, D.base.unitary.coefficientConjugation α ≠ α := by
  by_contra! h
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  have hsurj : Function.Surjective (Algebra.linearMap F D.base.M) := by
    intro m
    obtain ⟨a, ha⟩ := (D.base.fixedCoefficients m).mp (h m)
    exact ⟨a, ha⟩
  have hfin : Module.Finite F D.base.M := Module.finite_of_finrank_pos (by
    have := D.quadratic
    omega)
  have hle := LinearMap.finrank_range_le (Algebra.linearMap F D.base.M)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, D.quadratic] at hle
  omega

/-- Every base coefficient is `a + b α` for scalars `a, b` when `α` is not fixed. -/
theorem exists_scalar_add_scalar_mul (α : D.base.M)
    (hα : D.base.unitary.coefficientConjugation α ≠ α) (m : D.base.M) :
    ∃ a b : F, m = D.base.scalar a + D.base.scalar b * α := by
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  have hli : LinearIndependent F ![(1 : D.base.M), α] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
      exact ⟨(map_eq_zero_iff _ D.base.scalar_closedEmbedding.injective).mp hst, rfl⟩
    · exfalso
      apply hα
      have hα' : α = D.base.scalar (-(s / t)) := by
        have h1 : D.base.scalar t * α = D.base.scalar (-s) := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
          change D.base.scalar s + D.base.scalar t * α = 0 at hst
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_right hst
        have ht' : D.base.scalar t * D.base.scalar t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        calc α = D.base.scalar t⁻¹ * (D.base.scalar t * α) := by
                rw [← mul_assoc, mul_comm (D.base.scalar t⁻¹), ht', one_mul]
          _ = D.base.scalar (-(s / t)) := by
                rw [h1, ← map_mul]
                congr 1
                field_simp
      rw [hα']
      exact (D.base.fixedCoefficients _).mpr ⟨_, rfl⟩
  have hfin : Module.Finite F D.base.M := Module.finite_of_finrank_pos (by
    have := D.quadratic
    omega)
  have hspan : Submodule.span F (Set.range ![(1 : D.base.M), α]) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    rw [Fintype.card_fin, D.quadratic]
  have hm : m ∈ Submodule.span F {(1 : D.base.M), α} := by
    rw [← Matrix.range_cons_cons_empty, hspan]
    exact Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
  refine ⟨a, b, ?_⟩
  rw [← hab, Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- Every extended coefficient is `x₀ + x₁ α` with coefficients in the cyclic algebra. -/
theorem exists_upper_decomposition (α : D.base.M)
    (hα : D.base.unitary.coefficientConjugation α ≠ α) (y : D.upper.M) :
    ∃ x₀ x₁ : D.extension.L,
      y = D.upper.scalar x₀ + D.upper.scalar x₁ * D.coefficientExtend α := by
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  obtain ⟨t, rfl⟩ := D.tensorCoordinates.surjective y
  induction t using TensorProduct.inductionOn with
  | tmul s m =>
    obtain ⟨a, b, rfl⟩ := D.exists_scalar_add_scalar_mul α hα m
    refine ⟨s * algebraMap F D.extension.L a, s * algebraMap F D.extension.L b, ?_⟩
    rw [D.tensorCoordinates_tmul, map_add, map_mul, D.coefficientExtend_scalar,
      D.coefficientExtend_scalar, map_mul, map_mul]
    ring
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨a₀, a₁, ha⟩ := h₁
    obtain ⟨b₀, b₁, hb⟩ := h₂
    refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
    rw [map_add, ha, hb, map_add, map_add]
    ring

theorem coefficientAction_pow_extend (m : ℕ) (x : D.base.M) :
    (D.coefficientAction ^ m) (D.coefficientExtend x) = D.coefficientExtend x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', RingAut.mul_apply, ih, D.coefficientAction_extend]

theorem upper_conj_scalar (s : D.extension.L) :
    D.upper.unitary.coefficientConjugation (D.upper.scalar s) = D.upper.scalar s :=
  (D.upper.fixedCoefficients _).mpr ⟨s, rfl⟩

/-- A ring map out of the extended coefficients is determined by compatible maps on the
cyclic algebra and on the base coefficients. -/
theorem exists_upperRingHom {K : Type*} [CommRing K] (φ : F →+* K)
    (κ : D.extension.L →+* K) (hκ : ∀ a, κ (algebraMap F D.extension.L a) = φ a)
    (ι : D.base.M →+* K) (hι : ∀ a, ι (D.base.scalar a) = φ a) :
    ∃ Ψ : D.upper.M →+* K, ∀ (x : D.extension.L) (m : D.base.M),
      Ψ (D.upper.scalar x * D.coefficientExtend m) = κ x * ι m := by
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  let : Algebra F K := φ.toAlgebra
  let κA : D.extension.L →ₐ[F] K := { κ with commutes' := hκ }
  let ιA : D.base.M →ₐ[F] K := { ι with commutes' := hι }
  refine ⟨(Algebra.TensorProduct.lift κA ιA (fun _ _ => Commute.all _ _)).toRingHom.comp
    D.tensorCoordinates.symm.toRingHom, fun x m => ?_⟩
  rw [← D.tensorCoordinates_tmul]
  change Algebra.TensorProduct.lift κA ιA (fun _ _ => Commute.all _ _)
    (D.tensorCoordinates.symm (D.tensorCoordinates (x ⊗ₜ[F] m))) = κ x * ι m
  rw [RingEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul]
  rfl

set_option maxHeartbeats 400000 in
/-- The extended coefficients have completed coordinates as soon as the base coefficients
embed into the completed field compatibly with conjugation and the cyclic algebra has cycle
coordinates there. -/
theorem nonempty_fieldCompletedCoordinates_of [IsDomain (Integers F)]
    (ι : D.base.M →+* FractionRing (Integers F))
    (hιs : ∀ s, ι (D.base.scalar s) = completedBaseFieldMap F s)
    (hιFr : ∀ x, fractionArithmeticFrobenius F (ι x) =
      ι (D.base.unitary.coefficientConjugation x))
    (hιinj : Function.Injective ι) {k f j : ℕ}
    (κ : Fin (k + 1) → D.extension.L →+* FractionRing (Integers F))
    (hdeg : (k + 1) * f = D.degree) (hcop : j.Coprime D.degree)
    (hκs : ∀ r a, κ r (algebraMap F D.extension.L a) = completedBaseFieldMap F a)
    (hshift : ∀ (r : Fin k) x, κ r.castSucc ((D.generator ^ j) x) = κ r.succ x)
    (hwrap : ∀ x, κ (Fin.last k) ((D.generator ^ j) x) = fractionArithmeticFrobenius F (κ 0 x))
    (hinj : ∀ x, (∀ r, κ r x = 0) → x = 0)
    (hdesc : ∀ z : Fin (k + 1) → FractionRing (Integers F),
      (∀ r, (fractionArithmeticFrobenius F ^ f) (z r) = z r) → ∃ x, ∀ r, κ r x = z r) :
    Nonempty (FieldCompletedCoordinates D) := by
  obtain ⟨Ψ, hΨ₁⟩ : ∃ Ψ : Fin (k + 1) → D.upper.M →+* FractionRing (Integers F),
      ∀ r (x : D.extension.L) (m : D.base.M),
        Ψ r (D.upper.scalar x * D.coefficientExtend m) = κ r x * ι m := by
    choose Ψ hΨ using fun r => D.exists_upperRingHom (completedBaseFieldMap F) (κ r) (hκs r) ι hιs
    exact ⟨Ψ, hΨ⟩
  have hΨ (r : Fin (k + 1)) (x₀ x₁ : D.extension.L) (m : D.base.M) :
      Ψ r (D.upper.scalar x₀ + D.upper.scalar x₁ * D.coefficientExtend m) =
        κ r x₀ + κ r x₁ * ι m := by
    have h0 := hΨ₁ r x₀ 1
    simp only [map_one, mul_one] at h0
    rw [map_add, h0, hΨ₁]
  obtain ⟨α, hα⟩ := D.exists_coefficientConjugation_ne
  obtain ⟨β, β', hβ, hβ', hββ', hβ'β⟩ : ∃ β β' : FractionRing (Integers F),
      ι α = β ∧ ι (D.base.unitary.coefficientConjugation α) = β' ∧
      fractionArithmeticFrobenius F β = β' ∧ fractionArithmeticFrobenius F β' = β :=
    ⟨_, _, rfl, rfl, hιFr α, by rw [hιFr, D.base.coefficientConjugation_involutive]⟩
  have hne : β' - β ≠ 0 := by
    rw [← hβ, ← hβ']
    exact sub_ne_zero.mpr fun h => hα (hιinj h)
  have hconj (x₀ x₁ : D.extension.L) :
      D.upper.unitary.coefficientConjugation
          (D.upper.scalar x₀ + D.upper.scalar x₁ * D.coefficientExtend α) =
        D.upper.scalar x₀ + D.upper.scalar x₁ *
          D.coefficientExtend (D.base.unitary.coefficientConjugation α) := by
    rw [map_add, map_mul, D.upper_conj_scalar, D.upper_conj_scalar, D.coefficientExtend_conj]
  have hact (x₀ x₁ : D.extension.L) :
      (D.coefficientAction ^ j) (D.upper.scalar x₀ + D.upper.scalar x₁ * D.coefficientExtend α) =
        D.upper.scalar ((D.generator ^ j) x₀) +
          D.upper.scalar ((D.generator ^ j) x₁) * D.coefficientExtend α := by
    rw [map_add, map_mul, D.coefficientAction_pow_scalar, D.coefficientAction_pow_scalar,
      D.coefficientAction_pow_extend]
  refine ⟨⟨k, f, j, hdeg, hcop, Ψ, fun r a => ?_, fun r y => ?_, fun y => ?_, fun y hy => ?_,
    fun u v huv => ?_⟩⟩
  · -- `F`-linearity
    have h := hΨ r (algebraMap F D.extension.L a) 0 1
    rw [map_zero, map_zero, zero_mul, zero_mul, add_zero, add_zero] at h
    rw [h, hκs]
  · obtain ⟨x₀, x₁, rfl⟩ := D.exists_upper_decomposition α hα y
    rw [hact, hΨ, hΨ, hshift, hshift]
  · obtain ⟨x₀, x₁, rfl⟩ := D.exists_upper_decomposition α hα y
    rw [hact, hΨ, hconj, hΨ, hwrap, hwrap, RingEquiv.map_add, RingEquiv.map_mul,
      hιFr (D.base.unitary.coefficientConjugation α), D.base.coefficientConjugation_involutive α]
  · obtain ⟨x₀, x₁, rfl⟩ := D.exists_upper_decomposition α hα y
    have hx₁ : x₁ = 0 := by
      refine hinj x₁ fun r => ?_
      obtain ⟨h₁, h₂⟩ := hy r
      rw [hΨ, hβ] at h₁
      rw [hconj, hΨ, hβ'] at h₂
      have h3 : κ r x₁ * (β' - β) = 0 := by
        linear_combination h₂ - h₁
      exact (mul_eq_zero.mp h3).resolve_right hne
    have hx₀ : x₀ = 0 := by
      refine hinj x₀ fun r => ?_
      have h₁ := (hy r).1
      rw [hΨ, hx₁, map_zero, zero_mul, add_zero] at h₁
      exact h₁
    rw [hx₀, hx₁, map_zero, zero_mul, add_zero]
  · -- descent
    let a : FractionRing (Integers F) × FractionRing (Integers F) → FractionRing (Integers F) :=
      fun p => (p.1 * β' - p.2 * β) / (β' - β)
    let b : FractionRing (Integers F) × FractionRing (Integers F) → FractionRing (Integers F) :=
      fun p => (p.2 - p.1) / (β' - β)
    have ha (p) : a (pairFrobenius F p) = fractionArithmeticFrobenius F (a p) :=
      (ringEquiv_pair_coeff (fractionArithmeticFrobenius F) β β' p.1 p.2 hne hββ' hβ'β).1
    have hb (p) : b (pairFrobenius F p) = fractionArithmeticFrobenius F (b p) :=
      (ringEquiv_pair_coeff (fractionArithmeticFrobenius F) β β' p.1 p.2 hne hββ' hβ'β).2
    obtain ⟨x₀, hx₀⟩ := hdesc (fun r => a (u r, v r))
      (fun r => fixed_of_pairFrobenius_iterate F a ha f _ (huv r))
    obtain ⟨x₁, hx₁⟩ := hdesc (fun r => b (u r, v r))
      (fun r => fixed_of_pairFrobenius_iterate F b hb f _ (huv r))
    refine ⟨D.upper.scalar x₀ + D.upper.scalar x₁ * D.coefficientExtend α, fun r => ⟨?_, ?_⟩⟩
    · rw [hΨ, hx₀, hx₁, hβ]
      exact (solve_pair β β' (u r) (v r) hne).1
    · rw [hconj, hΨ, hx₀, hx₁, hβ']
      exact (solve_pair β β' (u r) (v r) hne).2

/-- In the quadratic field case the extended coefficients have completed coordinates. -/
theorem nonempty_fieldCompletedCoordinates (hC : IsField D.base.M) :
    Nonempty (FieldCompletedCoordinates D) := by
  obtain ⟨hDom, hDVR, -, -, -⟩ := fixedPoints_arithmeticFrobenius_pow F
  obtain ⟨ι, hιs, hιFr, -, -, -⟩ := SimilitudeModel.exists_fieldCoefficientEmbedding F D.base hC
  have hιinj : Function.Injective ι := by
    intro x y hxy
    by_contra hxy'
    obtain ⟨z, hz⟩ := hC.mul_inv_cancel (sub_ne_zero.mpr hxy')
    have h := congrArg ι hz
    rw [map_mul, map_one, map_sub, hxy, sub_self, zero_mul] at h
    exact zero_ne_one h
  obtain ⟨k, f, j, κ, hdeg, hcop, hκs, hshift, hwrap, hinj, hdesc⟩ :=
    D.extension.exists_completedCycleCoordinates D.cyclic
  exact D.nonempty_fieldCompletedCoordinates_of ι hιs hιFr hιinj κ hdeg hcop hκs hshift hwrap
    hinj hdesc

end Construction

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
