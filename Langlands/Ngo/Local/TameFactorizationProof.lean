import Langlands.Ngo.Local.TameFactorization
import Langlands.Ngo.Local.TameGeneratorProof
import Langlands.LocalField.TameLaurentCoordinates
import Mathlib.FieldTheory.Galois.Infinite

/-! # Kummer factorization of finite prime-to-characteristic inertia images -/

set_option autoImplicit false
noncomputable section

universe u v

namespace Langlands.Ngo.Local

open IntermediateField Module

variable {k : Type u} [Field k]

private lemma parameter_eq :
    parameter k = algebraMap (PowerSeries k) (GeometricClosure k) PowerSeries.X := by
  rw [IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k)]
  rfl

private lemma parameter_ne_zero : parameter k ≠ 0 := by
  unfold parameter
  apply (_root_.map_ne_zero _).mpr
  exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).mpr
    PowerSeries.X_ne_zero

private lemma map_constantMap (σ : Inertia k) (ζ : k) :
    σ (constantMap k ζ) = constantMap k ζ :=
  σ.commutes _

/-- Powers of a rotation of `u` rotate it by the powers of the constant. -/
private lemma pow_apply_of_apply {σ : Inertia k} {ζ : k} {x : GeometricClosure k}
    (hσ : σ x = constantMap k ζ * x) (i : ℕ) : (σ ^ i) x = constantMap k (ζ ^ i) * x := by
  induction i with
  | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hσ, map_mul, map_constantMap, ih, pow_succ, map_mul,
      mul_assoc, mul_left_comm]

variable {G : Type v} [Group G]

/-- The kernel of an open-kernel homomorphism as a closed subgroup. -/
private abbrev kerClosed (π : Inertia k →* G) (hπ : IsOpen (π.ker : Set (Inertia k))) :
    ClosedSubgroup (Inertia k) :=
  ⟨π.ker, Subgroup.isClosed_of_isOpen _ hπ⟩

private lemma fixingSubgroup_monodromyField (π : Inertia k →* G)
    (hπ : IsOpen (π.ker : Set (Inertia k))) :
    (monodromyField π).fixingSubgroup = π.ker :=
  InfiniteGalois.fixingSubgroup_fixedField (kerClosed π hπ)

private lemma finiteDimensional_monodromyField (π : Inertia k →* G)
    (hπ : IsOpen (π.ker : Set (Inertia k))) :
    FiniteDimensional (LaurentSeries k) (monodromyField π) := by
  apply (InfiniteGalois.isOpen_iff_finite (monodromyField π)).mp
  rw [fixingSubgroup_monodromyField π hπ]
  exact hπ

private lemma isGalois_monodromyField (π : Inertia k →* G)
    (hπ : IsOpen (π.ker : Set (Inertia k))) :
    IsGalois (LaurentSeries k) (monodromyField π) := by
  apply (InfiniteGalois.normal_iff_isGalois (monodromyField π)).mp
  rw [fixingSubgroup_monodromyField π hπ]
  infer_instance

private lemma finrank_monodromyField (π : Inertia k →* G)
    (hπ : IsOpen (π.ker : Set (Inertia k))) :
    finrank (LaurentSeries k) (monodromyField π) = Nat.card π.range := by
  have := finiteDimensional_monodromyField π hπ
  have := isGalois_monodromyField π hπ
  have : (kerClosed π hπ).Normal := MonoidHom.normal_ker π
  rw [← IsGalois.card_aut_eq_finrank]
  calc Nat.card Gal(monodromyField π/LaurentSeries k)
      = Nat.card (Inertia k ⧸ π.ker) :=
        Nat.card_congr (InfiniteGalois.normalAutEquivQuotient (kerClosed π hπ)).toEquiv.symm
    _ = Nat.card π.range := Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv

/-- An element fixing a generator of the monodromy field lies in the kernel. -/
private lemma mem_ker_iff (π : Inertia k →* G) (hπ : IsOpen (π.ker : Set (Inertia k)))
    {x : GeometricClosure k}
    (hx : monodromyField π = IntermediateField.adjoin (LaurentSeries k) {x}) (σ : Inertia k) :
    π σ = 1 ↔ σ x = x := by
  rw [← MonoidHom.mem_ker, ← fixingSubgroup_monodromyField π hπ]
  constructor
  · intro h
    exact (mem_fixingSubgroup_iff _ σ).mp h x (hx ▸ mem_adjoin_simple_self _ x)
  · intro h
    have hle : MulAction.stabilizer (Inertia k) x ≤ (monodromyField π).fixingSubgroup := by
      rw [← IntermediateField.le_iff_le, hx, adjoin_simple_le_iff, mem_fixedField_iff]
      intro τ hτ
      exact hτ
    exact hle h

/-- Kummer factorization of an open-kernel homomorphism to a finite group of order
invertible in the constants. -/
theorem tameFactorization : TameFactorizationStatement.{u, v} := by
  intro k _ _ G _ _ hG π hπ e
  have hdvd : e ∣ Nat.card G := Subgroup.card_subgroup_dvd_card π.range
  have he : (e : k) ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hdvd
    apply hG
    rw [hc, Nat.cast_mul, h, zero_mul]
  have hfin := finiteDimensional_monodromyField π hπ
  have hrank : finrank (LaurentSeries k) (monodromyField π) = e := finrank_monodromyField π hπ
  have hepos : 0 < e := Nat.card_pos
  -- A Kummer generator of the monodromy field.
  obtain ⟨x, hxpow, -⟩ := Langlands.LocalField.TameLaurent.exists_root k (monodromyField π)
    (by rw [hrank]; exact he)
  rw [hrank] at hxpow
  set u : GeometricClosure k := x.val with hu
  have hupow : u ^ e = parameter k := by
    rw [parameter_eq, hu, ← IntermediateField.coe_pow, hxpow]
    rfl
  have hupow' : u ^ e = algebraMap (PowerSeries k) (GeometricClosure k) PowerSeries.X := by
    rw [hupow, parameter_eq]
  have hadj : monodromyField π = IntermediateField.adjoin (LaurentSeries k) {u} := by
    symm
    apply IntermediateField.eq_of_le_of_finrank_eq
    · rw [adjoin_simple_le_iff]
      exact x.2
    · rw [hrank, PowerSeries.finrank_adjoin_of_pow_eq_X hepos.ne' hupow']
  have hker := mem_ker_iff π hπ hadj
  have hu0 : u ≠ 0 := by
    intro h
    apply parameter_ne_zero (k := k)
    rw [← hupow, h, zero_pow hepos.ne']
  -- The generator comparison.
  have hgen : ∀ (σ : Inertia k) (ζ : k), IsPrimitiveRoot ζ e → ActsBy k σ e ζ →
      Subgroup.zpowers (π σ) = π.range ∧ orderOf (π σ) = e := by
    intro σ ζ hζ hσ
    have hiff (i : ℕ) : (π σ) ^ i = 1 ↔ e ∣ i := by
      rw [← map_pow, hker, pow_apply_of_apply (hσ u hupow) i, ← hζ.pow_eq_one_iff_dvd]
      constructor
      · intro h
        apply (constantMap k).injective
        rw [map_one]
        exact mul_right_cancel₀ hu0 (h.trans (one_mul u).symm)
      · intro h
        rw [h, map_one, one_mul]
    have hord : orderOf (π σ) = e := Nat.dvd_antisymm
      (orderOf_dvd_iff_pow_eq_one.mpr ((hiff e).mpr dvd_rfl))
      ((hiff _).mp (pow_orderOf_eq_one _))
    refine ⟨?_, hord⟩
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le.mpr ⟨σ, rfl⟩
    · rw [Nat.card_zpowers, hord]
  refine ⟨hdvd, he, hfin, hrank, ⟨u, hupow, hadj, hker⟩, ?_, ?_, hgen⟩
  · -- Factorization through the tame quotient.
    have hwild : wildInertia k ≤ π.ker := fun σ hσ =>
      (hker σ).mpr (hσ e he u hupow)
    refine ⟨QuotientGroup.lift (wildInertia k) π hwild, ?_, ?_⟩
    · ext σ
      rfl
    · intro f hf
      apply QuotientGroup.monoidHom_ext
      change f.comp (tameProjection k) =
        (QuotientGroup.lift (wildInertia k) π hwild).comp (tameProjection k)
      rw [hf]
      ext σ
      rfl
  · -- Cyclicity from a primitive rotation.
    have : NeZero (e : k) := ⟨he⟩
    have : NeZero e := ⟨hepos.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k e
    obtain ⟨σ, -, hσ, -⟩ := tameGenerator k e he ζ hζ
    have hact : ActsBy k σ e ζ := by
      have := hσ e dvd_rfl
      rwa [Nat.div_self hepos, pow_one] at this
    rw [← (hgen σ ζ hζ hact).1]
    infer_instance

end Langlands.Ngo.Local
