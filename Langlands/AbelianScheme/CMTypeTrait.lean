import Langlands.AbelianVariety.FiniteField.CMTypeReduction
import Langlands.AbelianVariety.FiniteField.WeilPowerComparisonProof
import Batteries.Tactic.OpenPrivate

/-! # A CM model with generic Lie character and special Frobenius -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Polynomial IsDedekindDomain
open Langlands.LocalGalois Langlands.AbelianVariety

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AbelianScheme

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
    {p : ℕ} [Fact p.Prime] (θ : ℂ ≃+* PadicAlgCl p) (Φ : Global.CMType L)

/-- An integral CM model with a specified embedding of the trait ring
and the full characteristic polynomial of the Lie action. -/
structure CMTypeTrait where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [charZero : CharZero R]
  [finite : Finite (ResidueField R)]
  [charP : CharP (ResidueField R) p]
  embedding : R →+* PadicAlgCl p
  injective : Function.Injective embedding
  integral : ∀ a, (PadicAlgCl.valued p).v (embedding a) ≤ 1
  model : AbelianScheme (Spec (.of R))
  action : 𝓞 L →+* End model
  dimension : model.HasRelativeDimension (CM.degree Φ)
  character : ∀ x : 𝓞 L, (CM.localAction model action x).charpoly.map embedding =
    ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (θ (σ.val x)))

attribute [instance] CMTypeTrait.ring CMTypeTrait.domain CMTypeTrait.dvr CMTypeTrait.charZero
  CMTypeTrait.finite CMTypeTrait.charP

namespace CM

open private finiteModel compare_polynomial from Langlands.AbelianScheme.CMTypeIntegralModelProof
attribute [local instance] padicDvr

theorem nonempty_trait : Nonempty (CMTypeTrait θ Φ) := by
  obtain ⟨K, _, _, _, i, B, b, hd, hb⟩ := finiteModel p θ.toRingHom Φ
  have hdeg : 2 * degree Φ = Module.finrank ℚ L := Φ.two_mul_card
  have hlt : degree Φ < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L)
    omega
  obtain ⟨E, G, a, e, hg, he⟩ := goodReduction (extensionIntegers ℚ_[p] K) B b hd hlt
  obtain ⟨j, hj, hjv, hc, hf, hp⟩ := extendTrait p i E
  refine ⟨{ R := E.ring, charZero := hc, finite := hf, charP := hp,
            embedding := j.comp (algebraMap E.ring E.fractionField),
            injective := j.injective.comp (IsFractionRing.injective E.ring E.fractionField),
            integral := hjv, model := G, action := a, dimension := hg, character := ?_ }⟩
  intro x
  have h := compare_polynomial (algebraMap K E.fractionField)
    (algebraMap E.ring E.fractionField) b a e x (he x)
  rw [← Polynomial.map_map, ← h, Polynomial.map_map, hj]
  exact hb x

end CM

namespace CMTypeTrait

variable {θ Φ} (T : CMTypeTrait θ Φ)

abbrev special := (baseChange (Spec.map (CommRingCat.ofHom (residue T.R)))).obj T.model

abbrev specialAction : 𝓞 L →+* End T.special :=
  baseChangeOrderAction (Spec.map (CommRingCat.ofHom (residue T.R))) T.model T.action

theorem special_dimension : T.special.HasRelativeDimension (CM.degree Φ) :=
  T.model.hasRelativeDimension_baseChange _ T.dimension _

open FrobeniusWeil
open private Langlands.AbelianVariety.minpoly_of_frobenius_image from
  Langlands.AbelianVariety.FiniteField.CMTypeReduction

/-- The special Frobenius belongs to the CM order and satisfies the valuation
formula of the specified type. -/
theorem exists_frobenius :
    ∃ (b : ℕ) (π : 𝓞 L), 0 < b ∧ p ^ b = Nat.card (ResidueField T.R) ∧
      T.specialAction π = fieldFrobenius T.special ∧
      (∀ σ : L →+* ℂ, IsWeilQNumber (p ^ b) (σ π)) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
        (w.valuation L π) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
          (w.valuation L ((p : L) ^ b)) ^
            Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ Shimura.harrisPrime p θ.toRingHom σ = w} := by
  let k := ResidueField T.R
  let A := T.special
  let : IsAbelianVariety A.X := (isAbelianVariety_iff_geometricallyConnected A.X).mpr
    ⟨A.proper, A.smooth, A.geometricallyConnected⟩
  have hg : 2 * CM.degree Φ = Module.finrank ℚ L := Φ.two_mul_card
  obtain ⟨π, i, hi, hπ, he⟩ := fullDegreeFrobenius L k _ A T.specialAction hg T.special_dimension
  let := ZMod.algebra k p
  let b := Module.finrank (ZMod p) k
  have hq : p ^ b = Nat.card k := FiniteField.pow_finrank_eq_natCard p k
  refine ⟨b, π, Module.finrank_pos, hq, hπ, ?_, ?_⟩
  · intro σ
    rw [hq]
    apply abelianVarietyFrobeniusWeil k A.X
    rw [Langlands.AbelianVariety.minpoly_of_frobenius_image A i hi π he,
      ← minpoly.algHom_eq σ.toRatAlgHom σ.injective (π : L)]
    exact minpoly.aeval ℚ _
  · intro w hw
    obtain ⟨x, hx, hwx⟩ := exists_primeProjector p w
    have H := fieldFrobeniusLieRank L p k _ A T.specialAction hg T.special_dimension π hπ w hw x hx hwx
    have hc : ∀ σ : L →+* ℂ, x - 1 ∈ (Shimura.harrisPrime p θ.toRingHom σ).asIdeal ↔
        Shimura.harrisPrime p θ.toRingHom σ = w := fun σ =>
      hwx _ (Shimura.natCast_mem_harrisPrime p θ.toRingHom σ)
    have hLie := CM.special_rank θ.toRingHom Φ T.embedding T.integral A T.specialAction x hx
      _ (T.character x) (CM.charpoly_baseChange (residue T.R) T.model T.action x)
    rw [hLie, ← hq, Nat.cast_pow] at H
    simp_rw [hc] at H
    exact H

/-- Realize a common power inside the given order action, keeping the residue
field size and the exponent of Frobenius synchronized. -/
theorem exists_frobenius_power (a : ℕ) (x : 𝓞 L) (σ : L →+* ℂ)
    (hx : IsWeilQNumber (p ^ a) (σ x))
    (hv : ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      ∀ (c : ℕ) (y : L),
        (w.valuation L y) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
          (w.valuation L ((p : L) ^ c)) ^
            Nat.card {i : L →+* ℂ // i ∈ Φ ∧ Shimura.harrisPrime p θ.toRingHom i = w} →
        (w.valuation L x) ^ c = (w.valuation L y) ^ a) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ p ^ b = Nat.card (ResidueField T.R) ∧
      T.specialAction (x ^ (b * d)) = fieldFrobenius T.special ^ (a * d) := by
  obtain ⟨b, π, hb, hq, hπ, hw, hval⟩ := T.exists_frobenius
  obtain ⟨d, hd, he⟩ := weilPowerComparison L σ p a b x π hx (hw σ)
    (fun w h => hv w h b π (hval w h))
  have he' : x ^ (b * d) = π ^ (a * d) := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, map_pow]
    exact he
  refine ⟨b, d, hb, hd, hq, ?_⟩
  rw [he', map_pow, hπ]

end CMTypeTrait
end Langlands.AbelianScheme
