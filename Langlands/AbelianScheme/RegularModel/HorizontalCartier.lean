import Langlands.AlgebraicGeometry.Picard.PrimeDivisorEquations
import WeilConjectures.AlgebraicGeometry.Regular
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Cartier divisors through points of a regular scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open UniqueFactorizationMonoid

namespace Langlands.AbelianScheme

/-- In a factorial Noetherian local domain of dimension at least two, a
nonzero element is avoided by a principal prime of height one. -/
theorem exists_prime_not_dvd_of_two_le_ringKrullDim {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [UniqueFactorizationMonoid A]
    (hdim : 2 ≤ ringKrullDim A) {r : A} (hr : r ≠ 0) :
    ∃ a : A, Prime a ∧ ¬ a ∣ r := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors := (normalizedFactors r).toFinset
  let F : Set (Ideal A) := insert ⊥ ((fun b : A ↦ Ideal.span {b}) '' (factors : Set A))
  have hfin : F.Finite := (factors.finite_toSet.image _).insert _
  have hprime (I : Ideal A) (hI : I ∈ F) : I.IsPrime := by
    rcases hI with h | ⟨b, hb, rfl⟩
    · subst I
      infer_instance
    · have hp := prime_of_normalized_factor b (Multiset.mem_toFinset.mp hb)
      exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hheight (I : Ideal A) (hI : I ∈ F) : I.height ≤ 1 := by
    rcases hI with h | ⟨b, hb, rfl⟩
    · subst I
      simp
    · exact Ideal.height_span_singleton_le_one
        (prime_of_normalized_factor b (Multiset.mem_toFinset.mp hb)).not_isUnit
  have hmax : maximalIdeal A ∉ F := by
    intro hm
    have hdim' : ringKrullDim A ≤ 1 :=
      (ringKrullDim_le_iff_isMaximal_height_le 1).2 fun I hI ↦ by
        rw [IsLocalRing.eq_maximalIdeal hI]
        exact_mod_cast hheight (maximalIdeal A) hm
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hdim.trans hdim')
  have havoid : ¬ (maximalIdeal A : Set A) ⊆ ⋃ I ∈ F, (I : Set A) := by
    rw [Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite hfin ⊥ ⊥
      (fun I hI _ _ ↦ hprime I hI) bot_ne_top bot_ne_top]
    exact hmax
  obtain ⟨v, hvm, hv⟩ := Set.not_subset.mp havoid
  have v0 : v ≠ 0 := by
    intro hv0
    apply hv
    exact Set.mem_iUnion₂.mpr ⟨⊥, Set.mem_insert _ _, by simp [hv0]⟩
  have hvf : normalizedFactors v ≠ 0 := by
    intro hv₀
    exact (IsLocalRing.mem_maximalIdeal v).mp hvm ((normalizedFactors_eq_zero_iff v0).mp hv₀)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hvf
  refine ⟨a, prime_of_normalized_factor a ha, fun har ↦ hv ?_⟩
  have hm : a ∈ normalizedFactors r := (mem_normalizedFactors_iff' hr).2
    ⟨irreducible_of_normalized_factor a ha, normalize_normalized_factor a ha, har⟩
  exact Set.mem_iUnion₂.mpr ⟨Ideal.span {a},
    Set.mem_insert_of_mem _ ⟨a, Multiset.mem_toFinset.mpr hm, rfl⟩,
    Ideal.mem_span_singleton.mpr (dvd_of_mem_normalizedFactors ha)⟩

open Langlands.AlgebraicGeometry.Picard.PrimeDivisor

/-- At a point whose local ring has dimension at least two, a regular integral
scheme has a coheight-one generization in the nonvanishing locus of any given
nonzero function. Its reduced closure is an effective Cartier divisor. -/
theorem exists_cartier_generization_in_basicOpen {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsRegular X] (a : X)
    (hdim : 2 ≤ ringKrullDim (X.presheaf.stalk a)) {r : Γ(X, ⊤)} (hr : r ≠ 0) :
    ∃ z : X, z ⤳ a ∧ z ∈ X.basicOpen r ∧ Order.coheight z = 1 ∧
      (closureIdeal z).IsInvertible := by
  obtain ⟨U, hU, ha, -⟩ := exists_isAffineOpen_mem_and_subset (show a ∈ (⊤ : X.Opens) from trivial)
  let A := X.presheaf.stalk a
  let rU := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r
  let rA := X.presheaf.germ U a ha rU
  have hrA : rA ≠ 0 := by
    change (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.presheaf.germ U a ha) r ≠ 0
    rw [X.presheaf.germ_res']
    exact (map_ne_zero_iff _ (germ_injective_of_isIntegral X a (Opens.mem_top a))).mpr hr
  have : UniqueFactorizationMonoid A := IsRegular.uniqueFactorizationMonoid_stalk a
  obtain ⟨t, ht, hrt⟩ := exists_prime_not_dvd_of_two_le_ringKrullDim hdim hrA
  let P : Ideal A := Ideal.span {t}
  have hP : P.IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  let q := hU.primeIdealOf ⟨a, ha⟩
  let : Algebra Γ(X, U) A := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨a, ha⟩
  have hloc : IsLocalization q.asIdeal.primeCompl A := hU.isLocalization_stalk ⟨a, ha⟩
  let p : PrimeSpectrum Γ(X, U) := ⟨P.under Γ(X, U), hP.comap _⟩
  let z := hU.fromSpec p
  have hpq : p ≤ q := by
    change P.under Γ(X, U) ≤ q.asIdeal
    intro b hb
    by_contra hbq
    have hu := IsLocalization.map_units A (⟨b, hbq⟩ : q.asIdeal.primeCompl)
    exact hP.ne_top (P.eq_top_of_isUnit_mem hb hu)
  have hza : z ⤳ a := by
    have haq : hU.fromSpec q = a := hU.fromSpec_primeIdealOf ⟨a, ha⟩
    exact haq ▸ ((PrimeSpectrum.le_iff_specializes _ _).mp hpq).map hU.fromSpec.continuous
  have hzr : z ∈ X.basicOpen r := by
    have hpre := hU.fromSpec_preimage_basicOpen rU
    have hrU : X.basicOpen rU = U ⊓ X.basicOpen r := by
      simpa only [rU] using X.basicOpen_res r (homOfLE (le_top : U ≤ ⊤)).op
    change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r
    refine (hU.fromSpec.preimage_mono (hrU ▸ inf_le_right)) ?_
    rw [hpre]
    exact fun hb ↦ hrt (Ideal.mem_span_singleton.mp hb)
  have hco : Order.coheight z = 1 := by
    let p' : Spec Γ(X, U) := p
    rw [show z = hU.fromSpec p' from rfl,
      coheight_eq_of_isOpenImmersion (x := p') hU.fromSpec, ← idealHeight_eq_coheight]
    exact (IsLocalization.height_under q.asIdeal.primeCompl P).trans
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) ht.not_isUnit)
  refine ⟨z, hza, hzr, hco, fun x ↦ ?_⟩
  obtain ⟨V, hxV, b, hb, hV⟩ :=
    exists_affine_equation z hco IsRegular.uniqueFactorizationMonoid_stalk x
  have : Nonempty V.1 := ⟨⟨x, hxV⟩⟩
  exact ⟨V, hxV, b, mem_nonZeroDivisors_of_ne_zero hb, hV⟩

end Langlands.AbelianScheme
