import Langlands.AlgebraicGeometry.FactorialAffineComplement
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents
import Langlands.AlgebraicGeometry.Picard.LocalEquationCartier
import Langlands.AlgebraicGeometry.Picard.PrincipalLocalization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nilpotent.Lemmas
import Langlands.AlgebraicGeometry.AffineComplementLocalEquations

/-! # Cartier divisors complementary to dense affine opens -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

open PrimeDivisor

private theorem exists_domain_affineOpen {X : Scheme.{u}} [NoetherianSpace X]
    (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ IsDomain Γ(X, U.1) := by
  obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
    isIrreducible_singleton
  let W := integralComponentOpen X hdom ⟨C, hC⟩
  have : IsIntegral W.toScheme := isIntegral_integralComponentOpen X hdom ⟨C, hC⟩
  let x' : W.toScheme := ⟨x, hxC (Set.mem_singleton x)⟩
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x' ∈ (⊤ : W.toScheme.Opens) from trivial)
  have : Nonempty V := ⟨⟨x', hxV⟩⟩
  exact ⟨⟨W.ι ''ᵁ V, hV.image_of_isOpenImmersion _⟩, ⟨x', hxV, rfl⟩,
    (W.ι.appIso V).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _⟩

/-- The reduced complement of a dense affine open in a separated Noetherian scheme
with factorial domain stalks is effective Cartier. -/
def DenseAffineCartierComplementStatement : Prop :=
  ∀ {X : Scheme.{u}} [IsNoetherian X] [X.IsSeparated],
    (∀ x : X, IsDomain (X.presheaf.stalk x)) →
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    ∀ {W : X.Opens}, IsAffineOpen W → Dense (W : Set X) →
    IsEffectiveCartierIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl⟩)

/-- The Cartier complement theorem for dense affine opens. -/
theorem denseAffineComplement_isEffectiveCartierIdeal :
    DenseAffineCartierComplementStatement.{u} := by
  classical
  intro X _ _ hdom hUFD W hW hdense
  let Z : Closeds X := ⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local I
  intro x
  obtain ⟨U, hxU, hΓ⟩ := exists_domain_affineOpen hdom x
  let A := X.presheaf.stalk x
  have := hdom x
  have := hUFD x
  let p := U.2.primeIdealOf ⟨x, hxU⟩
  let : Algebra Γ(X, U) A := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  let := U.2.isLocalization_stalk ⟨x, hxU⟩
  let J := (I.ideal U).map (algebraMap Γ(X, U) A)
  have hzero (q : Spec A) : J ≤ q.asIdeal ↔ X.fromSpecStalk x q ∉ W := by
    rw [Ideal.map_le_iff_le_comap, ← U.2.fromSpecStalk_eq_fromSpecStalk hxU,
      IsAffineOpen.fromSpecStalk, Scheme.Hom.comp_apply]
    change I.ideal U ≤ (Spec.map (X.presheaf.germ U.1 x hxU) q).asIdeal ↔ _
    rw [← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus]
    change Spec.map (X.presheaf.germ U.1 x hxU) q ∈
        PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' Z) : Set _) ↔ _
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, (Z.isClosed.preimage U.2.fromSpec.continuous).closure_eq]
    rfl
  have hUrad : (I.ideal U).radical = I.ideal U := by
    change (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' Z)).radical = _
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, (Z.isClosed.preimage U.2.fromSpec.continuous).closure_eq]
    rfl
  have hJrad : J.radical = J := by
    dsimp only [J]
    rw [← IsLocalization.map_radical p.asIdeal.primeCompl, hUrad]
  have hJ0 : J ≠ ⊥ := by
    obtain ⟨y, hyU, hyW⟩ := hdense.inter_open_nonempty U.1 U.1.isOpen ⟨x, hxU⟩
    have hj : I.ideal U ≠ ⊥ := by
      intro h
      have hE : y ∈ I.support := (Scheme.IdealSheafData.mem_support_iff_of_mem hyU).mpr
        (by simp [h, Scheme.mem_zeroLocus_iff])
      exact hE hyW
    apply hj.imp
    exact (Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective A
      (Ideal.primeCompl_le_nonZeroDivisors p.asIdeal))).mp
  have hprin := AffineComplementLocalEquations.radical_isPrincipal_of_minimalPrimes J
    (AffineComplementLocalEquations.exists_generator_minimalPrime hdom hUFD hW J hJ0 hzero)
  rw [hJrad] at hprin
  obtain ⟨g, hg, hgen⟩ := exists_numerator_generator p.asIdeal.primeCompl A (I.ideal U) hprin
  have hg0 : g ≠ 0 := by
    intro hz
    exact hJ0 (by simpa only [hz, map_zero, Ideal.span_singleton_zero] using hgen)
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨f, hf, hsmall⟩ := exists_principal_neighborhood p.asIdeal.primeCompl A
    (I.ideal U) (Ideal.fg_of_isNoetherianRing _) g hg hgen
  have hxf : x ∈ X.basicOpen f := by
    have hx' : U.2.fromSpec p ∈ X.basicOpen f := by
      rw [← U.2.fromSpec_image_basicOpen]
      exact ⟨p, hf, rfl⟩
    simpa only [p, U.2.fromSpec_primeIdealOf] using hx'
  let s := algebraMap Γ(X, U) Γ(X, X.basicOpen f) g
  let := U.2.isLocalization_basicOpen f
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ p.asIdeal.zero_mem)
  have : IsDomain Γ(X, X.basicOpen f) := IsLocalization.Away.isDomain _ hf0
  have hs0 : s ≠ 0 := by
    intro hs
    apply hg0
    exact (IsLocalization.injective Γ(X, X.basicOpen f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf0))
      (hs.trans (map_zero (algebraMap Γ(X, U) Γ(X, X.basicOpen f))).symm)
  refine ⟨X.affineBasicOpen (U := U) f, hxf, s, ?_, ?_⟩
  · rw [← I.map_ideal_basicOpen U f]
    change (I.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) = Ideal.span {s}
    exact hsmall Γ(X, X.basicOpen f) (IsLocalization.Away.algebraMap_isUnit f)
  · change IsSMulRegular Γ(X, X.basicOpen f) s
    exact IsSMulRegular.of_ne_zero hs0

end Langlands.AlgebraicGeometry.Picard
