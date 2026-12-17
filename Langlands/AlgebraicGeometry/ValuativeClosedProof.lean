import Langlands.AlgebraicGeometry.JetSpecialization
import Langlands.AlgebraicGeometry.ConstructibleGenerizations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Relative closedness of constructible jet loci by specialization -/

open Topology MvPolynomial

universe u v w

namespace Langlands.AffineJet

/-- Realize a pair of comparable primes as the generic and residue kernels of
one map into a valuation ring of an algebraically closed field. -/
private lemma valuation_pair {A : Type w} [CommRing A] (p q : PrimeSpectrum A) (hpq : p ≤ q) :
    ∃ (K : Type w) (_ : Field K) (_ : IsAlgClosed K) (R : ValuationSubring K) (g : A →+* R),
      RingHom.ker (R.subtype.comp g) = p.asIdeal ∧
      RingHom.ker ((IsLocalRing.residue R).comp g) = q.asIdeal := by
  let K := AlgebraicClosure p.asIdeal.ResidueField
  let i := algebraMap p.asIdeal.ResidueField K
  let f := i.comp (algebraMap A p.asIdeal.ResidueField)
  have hf : RingHom.ker f = p.asIdeal :=
    (RingHom.ker_comp_of_injective _ i.injective).trans (Ideal.ker_algebraMap_residueField _)
  have hu (x : q.asIdeal.primeCompl) : IsUnit (f x) := by
    apply isUnit_iff_ne_zero.mpr
    intro hx
    exact x.property (hpq (hf.le (RingHom.mem_ker.mpr hx)))
  let B := Localization.AtPrime q.asIdeal
  let l := algebraMap A B
  let F : B →+* K := IsLocalization.lift hu
  obtain ⟨R, hR, hlocal⟩ := IsLocalRing.exists_factor_valuationRing F
  let G : B →+* R := F.codRestrict R.toSubring hR
  have : IsLocalHom G := hlocal
  refine ⟨K, inferInstance, inferInstance, R, G.comp l, ?_, ?_⟩
  · change RingHom.ker (F.comp l) = p.asIdeal
    have hFl : F.comp l = f := IsLocalization.lift_comp hu
    exact (congrArg RingHom.ker hFl).trans hf
  · rw [← RingHom.comap_ker, IsLocalRing.ker_residue, ← Ideal.comap_comap,
      IsLocalRing.maximalIdeal_comap]
    exact Localization.AtPrime.under_maximalIdeal

/-- A valuation-ring specialization test for relative closedness in jet space. -/
theorem valuativeClosed : ValuativeClosedStatement.{u, v} := by
  intro k _ J _ N S Z hS hZ hSZ htest
  have heq : S = Z ∩ closure S := by
    refine Set.Subset.antisymm (Set.subset_inter hSZ subset_closure) ?_
    rintro q ⟨hqZ, hq⟩
    change IsConstructible (X := PrimeSpectrum (MvPolynomial (J × Fin N) k)) S at hS
    obtain ⟨p, hp, hpq⟩ :=
      Langlands.AlgebraicGeometry.exists_specializes_of_mem_closure_of_isConstructible hS hq
    obtain ⟨K, _, _, R, g, hgen, hres⟩ := valuation_pair p q
      ((PrimeSpectrum.le_iff_specializes p q).mpr hpq)
    let φ : k →+* R := g.comp C
    let z : J × Fin N → R := g ∘ X
    have heval : eval₂Hom φ z = g := by
      apply MvPolynomial.ringHom_ext
      · intro c
        exact eval₂Hom_C φ z c
      · intro j
        exact eval₂Hom_X' φ z j
    have hker {L : Type (max u v)} [Field L] (ψ : R →+* L) :
        RingHom.ker (eval₂Hom (ψ.comp φ) (ψ ∘ z)) = RingHom.ker (ψ.comp g) := by
      rw [Function.comp_def, ← comp_eval₂Hom, heval]
    have h₁ : point (R.subtype.comp φ) (R.subtype ∘ z) = p :=
      PrimeSpectrum.ext ((hker R.subtype).trans hgen)
    have h₂ : point ((IsLocalRing.residue R).comp φ) (IsLocalRing.residue R ∘ z) = q :=
      PrimeSpectrum.ext ((hker (IsLocalRing.residue R)).trans hres)
    have h := htest K R φ z (h₁.symm ▸ hp) (h₂.symm ▸ hqZ)
    exact h₂ ▸ h
  constructor
  · have hpre : (Subtype.val ⁻¹' S : Set Z) = Subtype.val ⁻¹' closure S := by
      ext x
      exact ⟨fun hx => subset_closure hx, fun hx => heq.ge ⟨x.property, hx⟩⟩
    rw [hpre]
    exact isClosed_closure.preimage continuous_subtype_val
  · rw [heq]
    exact hZ.inter isClosed_closure.isLocallyClosed

end Langlands.AffineJet
