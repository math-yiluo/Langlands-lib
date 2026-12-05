import Langlands.Covering.KazhdanPatterson.KPRankOneCocycle
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof

/-! # Kazhdan–Patterson, Theorem I.2.6: the Weyl composition law of the normalized intertwiners -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection)
open GaloisCohomology (unitsPow UnitsModPow mem_unitsPow)

universe u

section Pairing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

/-- The arithmetic Hilbert symbol and its inverse are skew. -/
theorem hilbertNormResiduePairing_skew {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have hs : KTheory.hilbertNormResiduePairing hζ b a =
      (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ := by
    rw [KTheory.hilbertNormResiduePairing_apply, KTheory.hilbertNormResiduePairing_apply]
    exact eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with rfl | rfl
  · exact hs
  · simp only [MonoidHom.inv_apply, hs]

/-- The radical of the arithmetic Hilbert symbol (or its inverse) in the first variable is the
    subgroup of `n`-th powers. -/
theorem hilbertNormResiduePairing_radical {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (a : Fˣ) : (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a := by
  set s := KTheory.hilbertNormResiduePairing hζ with hsdef
  have hiff : (∀ b, H a b = 1) ↔ ∀ b, s a b = 1 := by
    rcases hH with rfl | rfl
    · exact Iff.rfl
    · simp only [MonoidHom.inv_apply, inv_eq_one]
  rw [hiff]
  constructor
  · intro h
    have hinj := (KTheory.hilbertNormResidue_localLaws hζ).2.1
    have hq : KTheory.pairingOnUnitPowerQuotient n s (a : UnitsModPow F n) =
        KTheory.pairingOnUnitPowerQuotient n s 1 := by
      rw [map_one]
      refine MonoidHom.ext fun y => ?_
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      rw [KTheory.pairingOnUnitPowerQuotient_mk, h b, MonoidHom.one_apply]
    have ha := hinj hq
    exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ha)
  · rintro ⟨v, rfl⟩ b
    rw [map_pow, MonoidHom.pow_apply]
    exact Subtype.ext ((mem_rootsOfUnity n _).mp (s v b).2)

end Pairing

/-- Kazhdan–Patterson, Theorem I.2.6, from the Laurent continuation of the pole-cleared standard
    intertwiners (Proposition I.2.3(b) and p. 66). -/
theorem kpNormalizedWeylIntertwining_of_rationality
    (hrat : KPIntertwiningRationalityStatement.{u}) : KPNormalizedWeylIntertwiningStatement.{u} := by
  intro F _ _ _ _ s n _ hζ hn H hH c hc ψ hψ hA σ D ε hσ
  obtain ⟨ζ₀, hζ₀'⟩ := hζ
  have hζ₀ : IsPrimitiveRoot ζ₀ n := (mem_primitiveRoots (NeZero.pos n)).mp hζ₀'
  refine kpNormalizedWeylIntertwiningAtCover_of_rankOne hn H c hA hσ
    (hrat F s n ⟨ζ₀, hζ₀'⟩ hn H hH c hc ψ hψ D ε hσ) ?_
  intro ϖ hϖ μF hμF hex X k k' hk g₁ g₂ h₁ h₂ h₁₂
  obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin s, i.castSucc = k ∧ i.succ = k' :=
    ⟨⟨k.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
  exact kpCanonicalCocycleAt_simpleSwap hμF hex hζ₀
    (hilbertNormResiduePairing_skew ⟨ζ₀, hζ₀'⟩ hH) (hilbertNormResiduePairing_radical ⟨ζ₀, hζ₀'⟩ hH)
    X i h₁ h₂ h₁₂

/-- Kazhdan–Patterson, Theorem I.2.6: the normalized standard intertwiners of a genuine
    principal series of the Kazhdan–Patterson cover satisfy the Weyl composition law. -/
theorem kpNormalizedWeylIntertwining : KPNormalizedWeylIntertwiningStatement.{u} :=
  kpNormalizedWeylIntertwining_of_rationality kpIntertwiningRationality

end Langlands.KazhdanPatterson
