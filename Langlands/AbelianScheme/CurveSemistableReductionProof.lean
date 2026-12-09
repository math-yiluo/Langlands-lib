import Langlands.AbelianScheme.CurveSemistableReductionStatement
import Langlands.AbelianScheme.CurvePicardTorsionExtensionProof
import Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionStatement
import Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionProof
import WeilConjectures.AlgebraicGeometry.Curve.BaseChange

/-! # The semistable reduction theorem for curves

A smooth proper geometrically connected curve over the fraction field of a discrete valuation
ring acquires, over a finite separable extension, normal semistable models over the discrete
valuation rings of that extension which dominate the given one (Bosch, Lütkebohmert and
Raynaud, *Néron Models*, §9.2, Theorem 7, localized). The proof chooses a prime `ℓ > 768 g`
invertible in the residue field, passes to an extension over which the curve has a rational
point and full `ℓ`-torsion in its Picard group, and applies semistable reduction of such curves
(Stacks Project, *Semistable Reduction*, Theorem 18.1). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The base change of a smooth proper geometrically connected curve along a field extension
is a smooth proper geometrically connected curve. -/
theorem IsSmoothProperCurve.pullback_snd_algebraMap {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)} (hc : IsSmoothProperCurve c) :
    IsSmoothProperCurve (pullback.snd c (Spec.algebraMap K K')) := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every field has primes `ℓ > N` which are nonzero in it. -/
theorem exists_prime_lt_natCast_ne_zero (k : Type*) [Field k] (N : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ N < ℓ ∧ (ℓ : k) ≠ 0 := by
  obtain ⟨ℓ, hle, hp⟩ := Nat.exists_infinite_primes (N + ringChar k + 1)
  refine ⟨ℓ, hp, by omega, fun h => ?_⟩
  rw [ringChar.spec] at h
  rcases hp.eq_one_or_self_of_dvd _ h with h₁ | h₁
  · exact CharP.ringChar_ne_one h₁
  · omega

/-- The semistable reduction theorem for curves follows from the existence of a finite
separable extension over which the curve has a rational point and full `ℓ`-torsion in its
Picard group, and from semistable reduction of curves with these properties. -/
theorem curveSemistableReduction_of_picardTorsion
    (hE : CurvePicardTorsionExtensionStatement.{u})
    (hM : CurveSemistableReductionOfPicardTorsionStatement.{u}) :
    CurveSemistableReductionStatement.{u} := by
  intro W L _ _ _ _ _ _ C c hc
  obtain ⟨ℓ, hℓ, hlt, hk⟩ :=
    exists_prime_lt_natCast_ne_zero (IsLocalRing.ResidueField W) (768 * c.genus)
  have hW : (ℓ : W) ≠ 0 := by
    intro h
    apply hk
    rw [← map_natCast (IsLocalRing.residue W), h, map_zero]
  have hL : (ℓ : L) ≠ 0 := by
    rw [← map_natCast (algebraMap W L)]
    exact fun h => hW ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective W L) _ h)
  obtain ⟨L', _, _, hfin, hsep, hpt, φ, hφ⟩ := hE L C c ℓ hc hL
  refine ⟨L', inferInstance, inferInstance, hfin, hsep, ?_⟩
  intro W' _ _ _ _ _ _ _ _ _ _
  have hc' : IsSmoothProperCurve (pullback.snd c (Spec.algebraMap L L')) :=
    hc.pullback_snd_algebraMap
  have hg : (pullback.snd c (Spec.algebraMap L L')).genus = c.genus := by
    obtain ⟨h₁, h₂, -⟩ := hc
    exact Scheme.Hom.genus_baseChangeField c L'
  have hk' : (ℓ : IsLocalRing.ResidueField W') ≠ 0 := by
    rw [← map_natCast (IsLocalRing.ResidueField.map (algebraMap W W'))]
    exact (map_ne_zero _).2 hk
  refine hM W' L' _ _ ℓ hc' hℓ hk' (hg ▸ hlt) hpt ?_
  rw [hg]
  exact ⟨φ, hφ⟩

/-- The semistable reduction theorem for curves follows from semistable reduction of curves
with a rational point and full `ℓ`-torsion in their Picard group. -/
theorem curveSemistableReduction_of_semistableReductionOfPicardTorsion
    (hM : CurveSemistableReductionOfPicardTorsionStatement.{u}) :
    CurveSemistableReductionStatement.{u} :=
  curveSemistableReduction_of_picardTorsion
    CurvePicardTorsionExtension.curvePicardTorsionExtension hM

/-- The semistable reduction theorem for curves (Bosch, Lütkebohmert and Raynaud, *Néron
Models*, §9.2, Theorem 7, localized at the maximal ideals of the integral closure). -/
theorem curveSemistableReduction : CurveSemistableReductionStatement.{u} :=
  curveSemistableReduction_of_semistableReductionOfPicardTorsion
    curveSemistableReductionOfPicardTorsion

end Langlands.AbelianScheme
