import Langlands.AbelianVariety.FiniteField.FullDegreeFrobenius
import Langlands.AbelianVariety.FiniteField.CMPrimeProjector
import Langlands.AbelianVariety.FiniteField.CMTypeReductionStatement
import Langlands.AbelianScheme.CMTypeIntegralModelProof
import Langlands.AbelianScheme.FieldFrobeniusLieRankProof
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange
import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Mathlib.FieldTheory.Finite.Extension

/-! # From CM integral models to Weil numbers and their powers -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.AbelianVariety

open FrobeniusWeil

variable {k L : Type} [Field k] [Finite k] [Field L] [NumberField L]

private instance (A : AbelianScheme (Spec (.of k))) : IsAbelianVariety A.X :=
  (isAbelianVariety_iff_geometricallyConnected A.X).mpr
    ⟨A.proper, A.smooth, A.geometricallyConnected⟩

private theorem minpoly_of_frobenius_image (A : AbelianScheme (Spec (.of k)))
    (i : L →ₐ[ℚ] AbelianScheme.End0 A) (hi : Function.Injective i) (π : L)
    (hπ : i π = endToEnd0 A (fieldFrobenius A)) :
    minpoly ℚ (frobenius0 A.X) = minpoly ℚ π := by
  rw [← minpoly.algHom_eq i hi π, hπ, ← minpoly.algHom_eq (end0ToAbelianScheme A.X)
    (end0ToAbelianScheme_injective A.X) (frobenius0 A.X), end0ToAbelianScheme_frobenius0]
  rfl

/-- The extension of degree `m` realizes the `m`-th power in the same field action. -/
theorem exists_frobenius_power_minpoly (A : AbelianScheme (Spec (.of k)))
    (i : L →ₐ[ℚ] AbelianScheme.End0 A) (hi : Function.Injective i) (π : L)
    (hπ : i π = endToEnd0 A (fieldFrobenius A)) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = Nat.card k ^ m ∧
      ∃ (B : Over (Spec (.of K))) (_ : GrpObj B) (_ : IsAbelianVariety B),
        minpoly ℚ (frobenius0 B) = minpoly ℚ (π ^ m) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : Fact (ringChar k).Prime := ⟨FiniteField.ringChar_prime⟩
  let K := FiniteField.Extension k (ringChar k) m
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let B := (AbelianScheme.baseChange b).obj A
  refine ⟨K, inferInstance, inferInstance, FiniteField.natCard_extension k (ringChar k) m,
    B.X, inferInstance, inferInstance, ?_⟩
  have hbc : Function.Injective (rationalBaseChangeEnd b A) := by
    intro x y h
    apply CategoryTheory.End.ext
    exact rationalBaseChangeIsFaithful_field b A A (congrArg CategoryTheory.End.asHom h)
  apply minpoly_of_frobenius_image B ((rationalBaseChangeEnd b A).comp i) (hbc.comp hi)
  have he := baseChange_map_fieldFrobenius_pow (L := K) A
  rw [show Module.finrank k K = m from FiniteField.finrank_extension k (ringChar k) m] at he
  rw [AlgHom.comp_apply, map_pow, hπ, ← map_pow]
  change rationalBaseChangeEnd b A (Rationalization.ofEnd A _) = _
  rw [rationalBaseChangeEnd_ofEnd]
  exact congrArg (fun f => Rationalization.ofEnd B (CategoryTheory.End.of f)) he

/-- Reduction to the existence of an integral CM model. -/
theorem cmTypeReduction_of_model (hModel : CMTypeIntegralModelStatement) :
    CMTypeReductionStatement := by
  intro L _ _ _ p _ θ Φ
  obtain ⟨R, _, _, _, _, _, _, g, B, ι, hg, hB, hLie⟩ := hModel L p θ Φ
  let k := ResidueField R
  let s := Spec.map (CommRingCat.ofHom (residue R))
  let A := (AbelianScheme.baseChange s).obj B
  let α := baseChangeOrderAction s B ι
  have hA := B.hasRelativeDimension_baseChange g hB s
  obtain ⟨π, i, hi, hπ, he⟩ := fullDegreeFrobenius L k g A α hg hA
  let := ZMod.algebra k p
  let b := Module.finrank (ZMod p) k
  have hq : p ^ b = Nat.card k := FiniteField.pow_finrank_eq_natCard p k
  refine ⟨b, π, Module.finrank_pos, RingOfIntegers.isIntegral_coe π, ?_, ?_, ?_⟩
  · intro σ
    rw [hq]
    apply abelianVarietyFrobeniusWeil k A.X
    rw [minpoly_of_frobenius_image A i hi π he,
      ← minpoly.algHom_eq σ.toRatAlgHom σ.injective (π : L)]
    exact minpoly.aeval ℚ _
  · intro w hw
    obtain ⟨x, hx, hwx⟩ := exists_primeProjector p w
    have H := fieldFrobeniusLieRank L p k g A α hg hA π hπ w hw x hx hwx
    have hc : ∀ σ : L →+* ℂ, x - 1 ∈ (Shimura.harrisPrime p θ.toRingHom σ).asIdeal ↔
        Shimura.harrisPrime p θ.toRingHom σ = w := fun σ =>
      hwx _ (Shimura.natCast_mem_harrisPrime p θ.toRingHom σ)
    rw [hLie x hx, ← hq, Nat.cast_pow] at H
    simp_rw [hc] at H
    exact H
  · intro m hm
    rw [pow_mul, hq]
    exact exists_frobenius_power_minpoly A i hi π he m hm

/-- Good reduction for each CM type, with the Shimura–Taniyama valuation formula
and Frobenius minimal polynomials over all finite extensions. -/
theorem cmTypeReduction : CMTypeReductionStatement :=
  cmTypeReduction_of_model cmTypeIntegralModel

end Langlands.AbelianVariety
