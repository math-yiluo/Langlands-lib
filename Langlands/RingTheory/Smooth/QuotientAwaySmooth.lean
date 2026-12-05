import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Localization.Away.Basic

/-! # A localized quotient that agrees with a smooth complete intersection

Let `I` be an ideal of a `k`-algebra `A`, let `g ∈ A`, and let `h₁, …, h_r ∈ I`. Suppose
`R = A_g ⧸ (h₁, …, h_r)` is standard smooth of relative dimension `n` over `k`, and some `a ∈ A`
kills the image of `I` in `R`. Then `(A ⧸ I)` localized at the class of `g a` is standard
smooth of relative dimension `n` over `k`: it is isomorphic to `R` localized at `a`.
-/

noncomputable section

namespace Langlands.RingTheory

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- **A localized quotient that agrees with a smooth complete intersection.** If
`A_g ⧸ (h₁, …, h_r)` is standard smooth of relative dimension `n`, all `h_j` lie in `I`, and
`a` kills the image of `I` in `A_g ⧸ (h₁, …, h_r)`, then `A ⧸ I` localized at the class of
`g * a` is standard smooth of relative dimension `n`. -/
theorem isStandardSmoothOfRelativeDimension_away_quotient {n r : ℕ} (I : Ideal A) (g a : A)
    (h : Fin r → A) (hhI : ∀ j, h j ∈ I)
    (hR : Algebra.IsStandardSmoothOfRelativeDimension n k
      (Localization.Away g ⧸
        Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (h j))))
    (ha : ∀ G ∈ I, Ideal.Quotient.mk
        (Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (h j)))
        (algebraMap A (Localization.Away g) (a * G)) = 0) :
    Algebra.IsStandardSmoothOfRelativeDimension n k
      (Localization.Away (Ideal.Quotient.mk I (g * a))) := by
  classical
  set J := Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (h j)) with hJdef
  let R := Localization.Away g ⧸ J
  let π : A →+* R := (Ideal.Quotient.mk J).comp (algebraMap A (Localization.Away g))
  let R' := Localization.Away (π a)
  let B := A ⧸ I
  let S := Localization.Away (Ideal.Quotient.mk I (g * a))
  -- from `S` to `R'`
  have hgR : IsUnit (π g) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map (Ideal.Quotient.mk J)
  have haR' : IsUnit (algebraMap R R' (π a)) := IsLocalization.Away.algebraMap_isUnit _
  have hkill : ∀ G ∈ I, (algebraMap R R').comp π G = 0 := by
    intro G hG
    have h1 : algebraMap R R' (π a) * algebraMap R R' (π G) = 0 := by
      rw [← map_mul, ← map_mul]
      change algebraMap R R' (Ideal.Quotient.mk J (algebraMap A (Localization.Away g) (a * G))) = 0
      rw [ha G hG, map_zero]
    exact haR'.mul_right_eq_zero.mp h1
  let φB : B →+* R' := Ideal.Quotient.lift I ((algebraMap R R').comp π) hkill
  have hφB : ∀ x : A, φB (Ideal.Quotient.mk I x) = algebraMap R R' (π x) := fun x =>
    Ideal.Quotient.lift_mk _ _ _
  have hφunit : IsUnit (φB (Ideal.Quotient.mk I (g * a))) := by
    rw [hφB, map_mul, map_mul]
    exact (hgR.map (algebraMap R R')).mul haR'
  let φ : S →+* R' := IsLocalization.Away.lift _ hφunit
  -- from `R'` to `S`
  let ιS : A →+* S := (algebraMap B S).comp (Ideal.Quotient.mk I)
  have hgaS' : IsUnit (algebraMap B S (Ideal.Quotient.mk I (g * a))) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hgaS : IsUnit (ιS g * ιS a) := by
    rw [← map_mul]
    exact hgaS'
  have hgS : IsUnit (ιS g) := isUnit_of_mul_isUnit_left hgaS
  have haS : IsUnit (ιS a) := isUnit_of_mul_isUnit_right hgaS
  let ψg : Localization.Away g →+* S := IsLocalization.Away.lift g hgS
  have hψg : ∀ x : A, ψg (algebraMap A (Localization.Away g) x) = ιS x := fun x =>
    IsLocalization.Away.lift_eq _ _ _
  have hJ : ∀ x ∈ J, ψg x = 0 := by
    intro x hx
    have hle : J ≤ RingHom.ker ψg := by
      rw [hJdef, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hψg]
      change algebraMap B S (Ideal.Quotient.mk I (h j)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hhI j), map_zero]
    exact hle hx
  let ψR : R →+* S := Ideal.Quotient.lift J ψg hJ
  have hψR : ∀ x : A, ψR (π x) = ιS x := by
    intro x
    change ψR (Ideal.Quotient.mk J _) = _
    rw [Ideal.Quotient.lift_mk, hψg]
  have hψa : IsUnit (ψR (π a)) := by rw [hψR]; exact haS
  let ψ : R' →+* S := IsLocalization.Away.lift _ hψa
  have hφι : ∀ x : A, φ (ιS x) = algebraMap R R' (π x) := by
    intro x
    change IsLocalization.Away.lift _ hφunit (algebraMap B S (Ideal.Quotient.mk I x)) = _
    rw [IsLocalization.Away.lift_eq, hφB]
  have hψπ : ∀ x : A, ψ (algebraMap R R' (π x)) = ιS x := by
    intro x
    change IsLocalization.Away.lift _ hψa (algebraMap R R' (π x)) = _
    rw [IsLocalization.Away.lift_eq, hψR]
  have h1 : ψ.comp φ = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I (g * a)))
    apply Ideal.Quotient.ringHom_ext
    ext x
    change ψ (φ (ιS x)) = ιS x
    rw [hφι, hψπ]
  have h2 : φ.comp ψ = RingHom.id R' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (π a))
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext x
    change φ (ψ (algebraMap R R' (π x))) = algebraMap R R' (π x)
    rw [hψπ, hφι]
  have hcomm : ∀ c : k, φ (algebraMap k S c) = algebraMap k R' c := by
    intro c
    have hS : algebraMap k S c = ιS (algebraMap k A c) := by
      change _ = algebraMap B S (Ideal.Quotient.mk I (algebraMap k A c))
      rw [IsScalarTower.algebraMap_apply k B S, Ideal.Quotient.mk_algebraMap]
    have hR' : algebraMap k R' c = algebraMap R R' (π (algebraMap k A c)) := by
      change _ = algebraMap R R'
        (Ideal.Quotient.mk J (algebraMap A (Localization.Away g) (algebraMap k A c)))
      rw [IsScalarTower.algebraMap_apply k R R', ← IsScalarTower.algebraMap_apply k A,
        Ideal.Quotient.mk_algebraMap]
    rw [hS, hR', hφι]
  let e : S ≃ₐ[k] R' :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom φ ψ h2 h1) hcomm
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R R' :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (π a)
  have hR'k : Algebra.IsStandardSmoothOfRelativeDimension (0 + n) k R' :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans (n := n) (m := 0) (R := k) (S := R) (T := R')
  rw [zero_add] at hR'k
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := n) e.symm

end Langlands.RingTheory
