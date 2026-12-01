import Langlands.Automorphic.Unramified.CyclicCuspidalFiberStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.CuspidalSpectralDeterminantTwist
import Langlands.Automorphic.CuspidalSpectralUniverseLift
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # The cyclic cuspidal fibre from power-trace recovery

Two full cuspidal classes whose supplied spectra have the same residue-degree
powers differ by a determinant twist by a Hecke character trivial on norms.
The proof compares the two families of twists by the powers of a norm-kernel
character `η`: at almost every place, orthogonality of the values of `η` turns
equality of residue-degree powers into equality of all power-trace sums of the
two families, and power-trace constituent recovery matches the families.
-/

noncomputable section

open scoped NumberField BigOperators

universe uF uE uS uT

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open CuspidalOperatorRealization

section Numerical

/-- The value of a power of a Hecke character at the chosen uniformizer. -/
private theorem finiteUniformizerValue_pow {F : Type uF} [Field F] [NumberField F]
    (η : HeckeCharacter F) (i : ℕ) (v : FinitePlace F) :
    (η ^ i).finiteUniformizerValue v = η.finiteUniformizerValue v ^ i :=
  ContinuousMonoidHom.pow_apply η i _

/-- Orthogonality at one place: if `ζ ^ n = 1` and `ζ` has order `f`, the
`k`th power traces of the twists of two spectra by `ζ ^ i`, `i < n`, have the
same sum as soon as the `f`th powers of the two spectra agree. -/
private theorem sum_twistedPowerTrace_eq {n f m : ℕ} (ζ : ℂˣ) (hζn : ζ ^ n = 1)
    (hζf : orderOf ζ = f) (a b : Eigenvalues m) (hab : a.power f = b.power f) (k : ℕ) :
    ∑ i : Fin n, ((ζ ^ (i : ℕ) : ℂˣ) : ℂ) ^ k * a.powerTrace k =
      ∑ i : Fin n, ((ζ ^ (i : ℕ) : ℂˣ) : ℂ) ^ k * b.powerTrace k := by
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  by_cases hk : ζ ^ k = 1
  · obtain ⟨j, rfl⟩ : f ∣ k := hζf ▸ orderOf_dvd_of_pow_eq_one hk
    rw [← Eigenvalues.powerTrace_power, ← Eigenvalues.powerTrace_power, hab]
  · have hx : ((ζ : ℂ) ^ k) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hζn, Units.val_one,
        one_pow]
    have hx1 : (ζ : ℂ) ^ k ≠ 1 := fun h =>
      hk (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))
    have h0 : ∑ i : Fin n, ((ζ ^ (i : ℕ) : ℂˣ) : ℂ) ^ k = 0 := by
      calc ∑ i : Fin n, ((ζ ^ (i : ℕ) : ℂˣ) : ℂ) ^ k
          = ∑ i : Fin n, ((ζ : ℂ) ^ k) ^ (i : ℕ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]
        _ = ∑ i ∈ Finset.range n, ((ζ : ℂ) ^ k) ^ i :=
            Fin.sum_univ_eq_sum_range (fun i => ((ζ : ℂ) ^ k) ^ i) n
        _ = 0 := by rw [geom_sum_eq hx1, hx, sub_self, zero_div]
    rw [h0, zero_mul, zero_mul]

end Numerical

/-- **AC89 III.3.1.** Two full cuspidal classes over `F` with supplied spectra
whose residue-degree powers agree at almost every place differ by a
finite-order determinant twist by a Hecke character trivial on norms from the
cyclic extension `E`. -/
theorem cyclicCuspidalFiber : CyclicCuspidalFiberStatement.{uF, uE, uS, uT} := by
  intro F E _ _ _ _ _ _ _ _ r c d s t hs ht hst
  classical
  -- Common factor universe for both attachments.
  have hs' : IsoClass.HasSpectralSystem.{uF, max uS uT} c s := by
    obtain ⟨S, P, hS, hP⟩ := hs
    exact ⟨S, P.universeLift.{uT}, hS, hP⟩
  have ht' : IsoClass.HasSpectralSystem.{uF, max uS uT} d t := by
    obtain ⟨S, Q, hS, hQ⟩ := ht
    exact ⟨S, Q.universeLift.{uS}, hS, hQ⟩
  -- A norm-kernel character and its local orders.
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{uF, uE} F E).1
  have hlocal := HeckeCharacter.cyclicNormKernelUnramifiedOrder.{uF, uE} F E η hη
  have hnorm : ∀ i : ℕ, (η ^ i).IsTrivialOnNorm E := fun i x => by
    rw [ContinuousMonoidHom.pow_apply, hη.isTrivialOnNorm x, one_pow]
  have hfin : ∀ i : ℕ, (η ^ i).HasFiniteOrder := fun i => (hnorm i).hasFiniteOrder E
  have hηn : η ^ Module.finrank F E = 1 := hη.isTrivialOnNorm.pow_finrank_eq_one E
  -- The two families of twists by the powers of `η`.
  let n := Module.finrank F E
  let C : Fin n → PositiveRankCuspidalClass F := fun i =>
    PositiveRankCuspidalClass.ofFixedRank (c.determinantTwist (η ^ (i : ℕ)) (hfin i))
  let D : Fin n → PositiveRankCuspidalClass F := fun i =>
    PositiveRankCuspidalClass.ofFixedRank (d.determinantTwist (η ^ (i : ℕ)) (hfin i))
  let sC : ∀ i, SpectralSystem (FinitePlace F) (C i).rank := fun i =>
    (SpectralSystem.scale (η ^ (i : ℕ)).finiteUniformizerValue s).restrict
      (s.exceptional ∪ (η ^ (i : ℕ)).finiteDeterminantTail (r + 1) (hfin i))
      Finset.subset_union_left
  let tD : ∀ i, SpectralSystem (FinitePlace F) (D i).rank := fun i =>
    (SpectralSystem.scale (η ^ (i : ℕ)).finiteUniformizerValue t).restrict
      (t.exceptional ∪ (η ^ (i : ℕ)).finiteDeterminantTail (r + 1) (hfin i))
      Finset.subset_union_left
  have hC : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{uF, max uS uT} (C i) (sC i) :=
    fun i => hs'.determinantTwist (η ^ (i : ℕ)) (hfin i)
  have hD : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{uF, max uS uT} (D i) (tD i) :=
    fun i => ht'.determinantTwist (η ^ (i : ℕ)) (hfin i)
  -- Equality of all positive power-trace sums of the two families.
  have hsame : (SpectralSystem.finiteSum sC).SamePowerTraces (SpectralSystem.finiteSum tD) := by
    rw [SpectralSystem.finiteSum_samePowerTraces_iff]
    filter_upwards [hst, hlocal] with v hv hηv
    obtain ⟨hsv, htv, hw⟩ := hv
    intro hs₀ ht₀ k _
    have hpow := (hw (placeAbove E v)).2
    have hord := (hηv.2 (placeAbove E v)).2
    have hζn : η.finiteUniformizerValue v ^ n = 1 := by
      rw [← finiteUniformizerValue_pow, hηn]
      rfl
    have hsC : ∀ i : Fin n,
        (sC i).powerTrace v (SpectralSystem.not_mem_exceptional sC v hs₀ i) k =
          ((η.finiteUniformizerValue v ^ (i : ℕ) : ℂˣ) : ℂ) ^ k *
            (s.eigenvalues v hsv).powerTrace k := by
      intro i
      rw [← finiteUniformizerValue_pow]
      exact SpectralSystem.scale_powerTrace _ s v _ k
    have htD : ∀ i : Fin n,
        (tD i).powerTrace v (SpectralSystem.not_mem_exceptional tD v ht₀ i) k =
          ((η.finiteUniformizerValue v ^ (i : ℕ) : ℂˣ) : ℂ) ^ k *
            (t.eigenvalues v htv).powerTrace k := by
      intro i
      rw [← finiteUniformizerValue_pow]
      exact SpectralSystem.scale_powerTrace _ t v _ k
    rw [Finset.sum_congr rfl fun i _ => hsC i, Finset.sum_congr rfl fun i _ => htD i]
    exact sum_twistedPowerTrace_eq _ hζn hord _ _ hpow k
  -- Power-trace constituent recovery matches the two families.
  obtain ⟨e, he⟩ := (cuspidalSpectralRigidity.{uF, max uS uT}).2.1 F n n C D sC tD hC hD hsame
  let i₀ : Fin n := ⟨0, Module.finrank_pos⟩
  have h₀ : c.determinantTwist (η ^ (i₀ : ℕ)) (hfin i₀) =
      d.determinantTwist (η ^ (e i₀ : ℕ)) (hfin (e i₀)) :=
    PositiveRankCuspidalClass.ofFixedRank_injective r (he i₀)
  have hc₀ := IsoClass.isFiniteOrderDeterminantTwist_determinantTwist c (η ^ (i₀ : ℕ)) (hfin i₀)
  have hd₀ := IsoClass.isFiniteOrderDeterminantTwist_determinantTwist d (η ^ (e i₀ : ℕ))
    (hfin (e i₀))
  rw [h₀] at hc₀
  refine ⟨η ^ (i₀ : ℕ) * (η ^ (e i₀ : ℕ))⁻¹, fun x => ?_, hc₀.trans hd₀.symm⟩
  change (η ^ (i₀ : ℕ)) (ideleClassNorm (K := F) (L := E) x) *
    ((η ^ (e i₀ : ℕ)) (ideleClassNorm (K := F) (L := E) x))⁻¹ = 1
  rw [hnorm _ x, hnorm _ x, inv_one, one_mul]

end Langlands.Automorphic.Unramified
