import Langlands.Correspondence.Laumon.ProPCoverEquivalence
import Langlands.Correspondence.Laumon.TorsorPullbackCharacters
import Langlands.RingTheory.ConnectedSpectrumLaurent

/-!
# The Artin–Schreier comparison of covers from the cohomological comparisons

Katz (1986), Proposition (1.4.2), p. 79, from Lemma (1.4.3), (1.4.5) and the review of free
pro-`p` groups in (2.3.4)–(2.3.8): the comparison of covers with `p`-group monodromy of
`Spec R[T]` and `Spec R((T⁻¹))` follows from the `𝔽_p`-cohomology of connected affine schemes,
the comparison of free pro-`p` groups, the Artin–Schreier cohomology of affine schemes and the
Artin–Schreier quotients of `R[T]` and `R((T⁻¹))`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry PreGaloisCategory Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

section FreeProP

variable (p : ℕ) [Fact p.Prime]

/-- By the second clause of the free pro-`p` comparison, restriction along `G → G(p)` is a
bijection from the continuous `𝔽_p`-characters of `G(p)` to those of `G`. -/
theorem bijective_comp_maximalProPQuotientMk (hFree : FreeProPComparisonStatement.{v})
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] :
    Function.Bijective fun χ : maximalProPQuotient p G →ₜ* Multiplicative (ZMod p) =>
      χ.comp (maximalProPQuotientMk p) := by
  refine ⟨fun χ₁ χ₂ h => ?_, fun ψ => ?_⟩
  · obtain ⟨χ, -, hχ⟩ := (hFree p).2.1 G (χ₁.comp (maximalProPQuotientMk p))
    have h₂ : ∀ g : G, χ₂ (QuotientGroup.mk g) = (χ₁.comp (maximalProPQuotientMk p)) g :=
      fun g => (DFunLike.congr_fun h g).symm
    exact (hχ χ₁ fun _ => rfl).trans (hχ χ₂ h₂).symm
  · obtain ⟨χ, hχ, -⟩ := (hFree p).2.1 G ψ
    exact ⟨χ, ContinuousMonoidHom.ext hχ⟩

/-- **Isomorphism of maximal pro-`p` quotients.** Let `ψ : G → H` be a continuous homomorphism of
profinite groups whose maximal pro-`p` quotients are free pro-`p` groups. If precomposition
with `ψ` is a bijection on continuous `𝔽_p`-characters, the induced map `G(p) → H(p)` is
bijective. -/
theorem bijective_maximalProPQuotientMap_of_free (hFree : FreeProPComparisonStatement.{v})
    {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (ψ : G →ₜ* H) (hG : IsFreeProPGroup p (maximalProPQuotient p G))
    (hH : IsFreeProPGroup p (maximalProPQuotient p H))
    (hψ : Function.Bijective fun χ : H →ₜ* Multiplicative (ZMod p) => χ.comp ψ) :
    Function.Bijective (maximalProPQuotientMap p ψ.toMonoidHom ψ.continuous) := by
  let Φ := maximalProPQuotientContinuousMap p ψ.toMonoidHom ψ.continuous
  have hsq : (fun χ : maximalProPQuotient p G →ₜ* Multiplicative (ZMod p) =>
        χ.comp (maximalProPQuotientMk p)) ∘
        (fun χ : maximalProPQuotient p H →ₜ* Multiplicative (ZMod p) => χ.comp Φ) =
      (fun χ : H →ₜ* Multiplicative (ZMod p) => χ.comp ψ) ∘
        (fun χ : maximalProPQuotient p H →ₜ* Multiplicative (ZMod p) =>
          χ.comp (maximalProPQuotientMk p)) :=
    funext fun _ => ContinuousMonoidHom.ext fun _ => rfl
  have hchar : Function.Bijective
      fun χ : maximalProPQuotient p H →ₜ* Multiplicative (ZMod p) => χ.comp Φ := by
    rw [← (bijective_comp_maximalProPQuotientMk p hFree G).of_comp_iff', hsq]
    exact hψ.comp (bijective_comp_maximalProPQuotientMk p hFree H)
  exact ((hFree p).2.2 _ _ Φ hG hH).1.2 hchar

end FreeProP

section ArtinSchreier

/-- **Pullback on `H¹(−, ℤ/p)` along `Spec R((T⁻¹)) → Spec R[T]`.** By the Artin–Schreier
cohomology of affine schemes, `H¹(Spec B, ℤ/p)` is the Artin–Schreier quotient `B/(F - 1)B`,
naturally in `B`; by the comparison of Artin–Schreier quotients of `R[T]` and `R((T⁻¹))`, the
pullback is therefore bijective. -/
theorem bijective_constantZModPullback_artinSchreierLaurent
    (hAS : AffineArtinSchreierCohomologyStatement.{u})
    (hL : ArtinSchreierLaurentPolynomialStatement.{u}) (p : ℕ) [Fact p.Prime] (R : Type u)
    [CommRing R] (hR : (p : R) = 0) :
    Function.Bijective (constantZModPullback p
      (Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R))) 1) := by
  have hB : (p : Polynomial R) = 0 := natCast_eq_zero_of_ringHom p Polynomial.C hR
  have hC : (p : LaurentSeries R) = 0 := natCast_eq_zero_of_ringHom p (artinSchreierLaurentHom R) hB
  obtain ⟨-, -, hsB, hkB, -, hnat⟩ := hAS p (Polynomial R) hB
  obtain ⟨-, -, hsC, hkC, -, -⟩ := hAS p (LaurentSeries R) hC
  let eB : artinSchreierQuotient p (Polynomial R) hB ≃+
      Sheaf.H ((Spec (.of (Polynomial R))).constantZMod p) 1 :=
    (QuotientAddGroup.quotientAddEquivOfEq hkB.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hsB)
  let eC : artinSchreierQuotient p (LaurentSeries R) hC ≃+
      Sheaf.H ((Spec (.of (LaurentSeries R))).constantZMod p) 1 :=
    (QuotientAddGroup.quotientAddEquivOfEq hkC.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hsC)
  have hsq : (constantZModPullback p (Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R))) 1)
      ∘ eB = eC ∘ artinSchreierQuotientMap p (artinSchreierLaurentHom R) hB := by
    funext a
    induction a using QuotientAddGroup.induction_on with
    | H b => exact hnat (LaurentSeries R) (artinSchreierLaurentHom R) b
  rw [← Function.Bijective.of_comp_iff _ eB.bijective, hsq]
  exact eC.bijective.comp (hL p R hR)

end ArtinSchreier

section Cohomology

universe u₁ u₂

set_option smartUnfolding false in
/-- Mathlib's `continuousCohomology.{u₁, u₂, u₃}` of a representation of a group `G : Type u₂`
uses the third universe only through `max u₂ u₃`, so it is the same for `u₃ = 0` and
`u₃ = u₂`. -/
theorem continuousCohomology_univ_eq {k : Type u₁} {G : Type u₂} [Ring k] [Group G]
    [TopologicalSpace k] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
    (A : TopRep.{u₂} k G) :
    continuousCohomology.{u₁, u₂, 0} n A = continuousCohomology.{u₁, u₂, u₂} n A :=
  rfl

end Cohomology

/-- By the `𝔽_p`-cohomology of connected affine schemes, the fundamental group of a connected
affine scheme on which `p` vanishes has `H²(π₁, 𝔽_p) = 0`; by the first clause of the free
pro-`p` comparison its maximal pro-`p` quotient is a free pro-`p` group. -/
theorem isFreeProPGroup_of_isAffine (hEt : AffineEtaleFundamentalGroupCohomologyStatement.{u})
    (hFree : FreeProPComparisonStatement.{u + 1}) (p : ℕ) [Fact p.Prime] (Z : Scheme.{u})
    [IsAffine Z] [ConnectedSpace Z] (hZ : (p : Γ(Z, ⊤)) = 0) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    IsFreeProPGroup p (maximalProPQuotient p (Aut (fiber z))) := by
  have h2 := (hEt p Z hZ Ω z).2 2 le_rfl
  rw [continuousCohomology_univ_eq] at h2
  exact (hFree p).1 (Aut (fiber z)) h2

/-- The `𝔽_p`-cohomology of connected affine schemes, the free pro-`p` comparison (for groups in
the universe of the fundamental groups of `u`-schemes), the Artin–Schreier cohomology of affine
schemes and the Artin–Schreier comparison of `R[T]` and `R((T⁻¹))` imply the comparison of
covers with `p`-group monodromy of `Spec R[T]` and `Spec R((T⁻¹))`. -/
def ArtinSchreierCoverComparisonReduction : Prop :=
  AffineEtaleFundamentalGroupCohomologyStatement.{u} → FreeProPComparisonStatement.{u + 1} →
    AffineArtinSchreierCohomologyStatement.{u} → ArtinSchreierLaurentPolynomialStatement.{u} →
      ArtinSchreierCoverComparisonStatement.{u}

/-- Proof of `ArtinSchreierCoverComparisonReduction`: connectedness from
`Langlands.RingTheory.Polynomial.connectedSpace_primeSpectrum` and
`Langlands.RingTheory.LaurentSeries.connectedSpace_primeSpectrum`; the bijection of maximal
pro-`p` quotients from `bijective_maximalProPQuotientMap_of_free`, whose hypotheses come from
`isFreeProPGroup_of_isAffine`, `bijective_constantZModPullback_iff` and
`bijective_constantZModPullback_artinSchreierLaurent`; the statements on covers from
`bijective_pullback_map`, `hasPGroupMonodromy_pullback` and `exists_pullback_iso`. -/
theorem artinSchreierCoverComparison_of_comparisons :
    ArtinSchreierCoverComparisonReduction.{u} := by
  intro hEt hFree hAS hL p _ R _ hR hconn
  have hR' : ConnectedSpace (PrimeSpectrum R) := hconn
  have hY : ConnectedSpace (Spec (.of (Polynomial R))) :=
    Langlands.RingTheory.Polynomial.connectedSpace_primeSpectrum
  have hX : ConnectedSpace (Spec (.of (LaurentSeries R))) :=
    Langlands.RingTheory.LaurentSeries.connectedSpace_primeSpectrum
  refine ⟨hY, hX, fun Ω _ _ x => ?_⟩
  have hB : (p : Polynomial R) = 0 := natCast_eq_zero_of_ringHom p Polynomial.C hR
  have hC : (p : LaurentSeries R) = 0 :=
    natCast_eq_zero_of_ringHom p (artinSchreierLaurentHom R) hB
  let f := Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R))
  have hΦ : Function.Bijective
      (maximalProPQuotientMap p (pullbackPathHom f x) (continuous_pullbackPathHom f x)) :=
    bijective_maximalProPQuotientMap_of_free p hFree (pullbackPathContinuousHom f x)
      (isFreeProPGroup_of_isAffine hEt hFree p _ (natCast_eq_zero_Γ_Spec p _ hC) x)
      (isFreeProPGroup_of_isAffine hEt hFree p _ (natCast_eq_zero_Γ_Spec p _ hB) (x ≫ f))
      ((bijective_constantZModPullback_iff f x p).1
        (bijective_constantZModPullback_artinSchreierLaurent hAS hL p R hR))
  exact ⟨⟨maximalProPQuotientMap p _ _, hΦ, fun _ => rfl⟩,
    fun E E' hE hE' => bijective_pullback_map f x p hΦ.2 hE hE',
    fun E hE => hasPGroupMonodromy_pullback f x p hE,
    fun D hD => exists_pullback_iso f x p hΦ hD⟩

end Langlands.Henniart.Laumon
