import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite
import WeilConjectures.FieldTheory.SeparablyGeneratedDifferentialsBasis

/-!
# Separating parameters of a function field

Let `F` be a function field over a finite field `k`. The module of Kähler differentials
`Ω[F⁄k]` is one-dimensional over `F`, with basis `dx` for a separating transcendental
element `x`. If `y ∈ F` has `dy ≠ 0`, then `y` is transcendental over `k`, and for every
subring `A` of `F` containing `y` over which `F` is an algebra compatibly with `k`, the
differentials `Ω[F⁄A]` vanish; when `A` is a field, `F` is then a finite separable extension
of `A`. Finally `d(xb) = b dx` when `db = 0`, so every nonzero `b` has `db ≠ 0` or
`d(xb) ≠ 0`.
-/

noncomputable section

open KaehlerDifferential Polynomial

namespace Langlands.Global

section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Over a perfect field, the differential of an algebraic element is zero. -/
theorem kaehlerD_eq_zero_of_isAlgebraic [PerfectField k] {y : F} (hy : IsAlgebraic k y) :
    D k F y = 0 := by
  have hsep : (minpoly k y).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hy.isIntegral)
  have h := (D k F).map_aeval (minpoly k y) y
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval k y))

/-- Over a perfect field, an element with nonzero differential is transcendental. -/
theorem transcendental_of_kaehlerD_ne_zero [PerfectField k] {y : F} (h : D k F y ≠ 0) :
    Transcendental k y :=
  fun hy => h (kaehlerD_eq_zero_of_isAlgebraic hy)

/-- If `Ω[F⁄k]` has a basis with one element, every differential is a multiple of any
nonzero differential `dy`. -/
theorem exists_eq_smul_kaehlerD (B : Module.Basis (Fin 1) F Ω[F⁄k]) {y : F}
    (hy : D k F y ≠ 0) (ω : Ω[F⁄k]) : ∃ c : F, ω = c • D k F y := by
  have h1 : ∀ η : Ω[F⁄k], η = B.repr η 0 • B 0 := fun η => by
    conv_lhs => rw [← B.sum_repr η]
    simp
  have hc : B.repr (D k F y) 0 ≠ 0 := fun h => hy (by rw [h1 (D k F y), h, zero_smul])
  refine ⟨B.repr ω 0 / B.repr (D k F y) 0, ?_⟩
  have hy' := h1 (D k F y)
  calc ω = B.repr ω 0 • B 0 := h1 ω
    _ = (B.repr ω 0 / B.repr (D k F y) 0) • (B.repr (D k F y) 0 • B 0) := by
        rw [smul_smul, div_mul_cancel₀ _ hc]
    _ = _ := by rw [← hy']

/-- The Leibniz rule gives `d(xb) = b dx` when `db = 0`; hence `d(xb) ≠ 0` when moreover
`b ≠ 0` and `dx ≠ 0`. -/
theorem kaehlerD_mul_ne_zero {x b : F} (hx : D k F x ≠ 0) (hb : b ≠ 0) (h : D k F b = 0) :
    D k F (x * b) ≠ 0 := by
  rw [Derivation.leibniz, h, smul_zero, zero_add]
  exact smul_ne_zero hb hx

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra A F] [IsScalarTower k A F]

/-- If every differential of `F/k` is a multiple of `dy` and `y` comes from `A`, then the
differentials of `F/A` vanish. -/
theorem subsingleton_kaehlerDifferential_of_forall_eq_smul {y : A}
    (hspan : ∀ ω : Ω[F⁄k], ∃ c : F, ω = c • D k F (algebraMap A F y)) :
    Subsingleton Ω[F⁄A] := by
  suffices (⊤ : Submodule F Ω[F⁄A]) ≤ ⊥ from
    (subsingleton_iff_forall_eq 0).mpr fun ω => this trivial
  rw [← span_range_derivation, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  obtain ⟨c, hc⟩ := hspan (D k F z)
  have h := congrArg (KaehlerDifferential.map k A F F) hc
  rw [map_D, map_smul, map_D] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Derivation.map_algebraMap,
    smul_zero] at h
  rw [SetLike.mem_coe, Submodule.mem_bot]
  exact h

theorem formallyUnramified_of_forall_eq_smul {y : A}
    (hspan : ∀ ω : Ω[F⁄k], ∃ c : F, ω = c • D k F (algebraMap A F y)) :
    Algebra.FormallyUnramified A F :=
  ⟨subsingleton_kaehlerDifferential_of_forall_eq_smul hspan⟩

/-- If `F` is essentially of finite type over `k`, then over a field `A` containing `y`,
`F` is finite. -/
theorem finite_of_forall_eq_smul [Algebra.EssFiniteType k F] {A : Type*} [Field A]
    [Algebra k A] [Algebra A F] [IsScalarTower k A F] {y : A}
    (hspan : ∀ ω : Ω[F⁄k], ∃ c : F, ω = c • D k F (algebraMap A F y)) :
    Module.Finite A F :=
  have := formallyUnramified_of_forall_eq_smul hspan
  have := Algebra.EssFiniteType.of_comp k A F
  Algebra.FormallyUnramified.finite_of_free A F

/-- If `F` is essentially of finite type over `k`, then over a field `A` containing `y`,
`F` is separable. -/
theorem isSeparable_of_forall_eq_smul [Algebra.EssFiniteType k F] {A : Type*} [Field A]
    [Algebra k A] [Algebra A F] [IsScalarTower k A F] {y : A}
    (hspan : ∀ ω : Ω[F⁄k], ∃ c : F, ω = c • D k F (algebraMap A F y)) :
    Algebra.IsSeparable A F := by
  have := formallyUnramified_of_forall_eq_smul hspan
  have := Algebra.EssFiniteType.of_comp k A F
  exact Algebra.FormallyUnramified.isSeparable A F

end Field

section FunctionField

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- A function field is essentially of finite type over its constants. -/
theorem essFiniteType_functionField : Algebra.EssFiniteType k F := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) :=
    .of_isLocalization _ (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType k (RatFunc k) := .comp k k[X] (RatFunc k)
  exact .comp k (RatFunc k) F

/-- The image of the variable is a transcendence basis of a function field. -/
theorem isTranscendenceBasis_algebraMap_X :
    IsTranscendenceBasis k fun _ : Unit => algebraMap (RatFunc k) F RatFunc.X := by
  have h0 := IsTranscendenceBasis.polynomial Unit k
  have : Algebra.IsAlgebraic k[X] (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors k[X])
  have h1 := h0.algebraMap_comp (A := RatFunc k)
  have h2 := h1.algebraMap_comp (A := F)
  convert h2 using 1
  funext
  simp [RatFunc.algebraMap_X]

/-- A function field over a finite field has an element `x` such that `dx` is a basis of
`Ω[F⁄k]`. -/
theorem exists_basis_kaehlerD [Finite k] :
    ∃ x : F, ∃ B : Module.Basis (Fin 1) F Ω[F⁄k], B 0 = D k F x := by
  have := essFiniteType_functionField k F
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hcard := hs.lift_cardinalMk_eq (isTranscendenceBasis_algebraMap_X k F)
  simp only [Cardinal.lift_natCast, Cardinal.mk_fintype,
    Fintype.card_unit, Nat.cast_one, Cardinal.lift_one, Nat.cast_eq_one] at hcard
  rw [Fintype.card_coe] at hcard
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hx : IsTranscendenceBasis k fun _ : Fin 1 => x := by
    let e : Fin 1 ≃ ({x} : Finset F) :=
      { toFun := fun _ => ⟨x, Finset.mem_singleton_self x⟩
        invFun := fun _ => 0
        left_inv := fun i => Subsingleton.elim _ _
        right_inv := fun i => Subsingleton.elim _ _ }
    exact (isTranscendenceBasis_equiv' e (f := ((↑) : ({x} : Finset F) → F))
      (g := fun _ : Fin 1 => x) (funext fun _ => rfl)).mpr hs
  have hrange : Set.range (fun _ : Fin 1 => x) = (({x} : Finset F) : Set F) := by simp
  have hxs : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun _ : Fin 1 => x)) F := by
    rw [hrange]
    exact hsep
  have hsepext : Algebra.IsSeparableExtension k F := fun E hE =>
    have := IntermediateField.essFiniteType_iff.mpr hE
    inferInstance
  obtain ⟨B, hB⟩ := exists_basis_differentials_of_separating_transcendenceBasis_basis
    (IntermediateField.fg_top k F) hsepext (fun _ : Fin 1 => x) hx hxs
  exact ⟨x, B, hB 0⟩

end FunctionField

end Langlands.Global
