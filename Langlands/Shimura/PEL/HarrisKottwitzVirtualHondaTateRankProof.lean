import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateRank
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCapacityProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLocalEndProof
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Detecting the full centralizer by dimension -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private extendCentralAction from Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLocalEndProof

private def modelEnd (M B C : Type) [Field M] [CommRing B] [Algebra M B]
    [AddCommGroup C] [Module M C] [FiniteDimensional M C] (n : ℕ)
    (hc : Module.finrank M C = n * n) :
    B ⊗[M] C ≃ₗ[B] Module.End B (Fin n → B) := by
  let P := Fin n → M
  let e : C ≃ₗ[M] Module.End M P := LinearEquiv.ofFinrankEq _ _ (by
    simp [hc, P, Module.End, Module.finrank_linearMap])
  let t := AlgEquiv.ofBijective (LinearMap.tensorProductEnd M B P) (virtualProjectiveEnd M B P)
  exact (LinearEquiv.baseChange M B C _ e).trans <| t.toLinearEquiv.trans (TensorProduct.piScalarRight M B B (Fin n)).conj

set_option maxHeartbeats 600000 in
theorem virtualEndRank {M L C V : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    [Field L] [Algebra ℚ L] [Ring C] [Algebra ℚ C] [Algebra M C] [IsScalarTower ℚ M C]
    [FiniteDimensional M C] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (F : L ⊗[ℚ] C →ₐ[L] Module.End L V) (n : ℕ) : VirtualEndRankStatement (M := M) F n := by
  unfold VirtualEndRankStatement
  intro full inj hc
  let B := L ⊗[ℚ] M
  let : Algebra M B := Algebra.TensorProduct.rightAlgebra
  obtain ⟨modV, tower, act, G, hinj, hsurj⟩ := extendCentralAction (M := M) F inj
  have : Module.Finite B V := Module.Finite.of_restrictScalars_finite L B V
  have : Algebra.FormallyUnramified ℚ M := Algebra.FormallyUnramified.of_isSeparable ℚ M
  have : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field L B
  have : IsArtinianRing B := IsArtinianRing.of_finite L B
  let U := Fin n → B
  let e := modelEnd M B C n hc
  let H := G.toLinearMap.comp e.symm.toLinearMap
  have hH : Function.Injective H := hinj.comp e.symm.injective
  obtain ⟨i, hi⟩ := virtualEndEmbedding H hH
  have dim : Module.finrank L U = n * Module.finrank ℚ M := by
    simp [U, B, Module.finrank_pi_fintype]
  have dim_of_full (h : full) : Module.finrank L V = n * Module.finrank ℚ M := by
    let j := (AlgEquiv.ofBijective G ⟨hinj, hsurj.mpr h⟩).toLinearEquiv.symm.trans e
    obtain ⟨k, hk⟩ := virtualEndEmbedding j.toLinearMap j.injective
    rw [← dim]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := k.restrictScalars L) hk)
      (LinearMap.finrank_le_finrank_of_injective (f := i.restrictScalars L) hi)
  have equiv (h : Module.finrank L V = n * Module.finrank ℚ M) : Nonempty (U ≃ₗ[B] V) := by
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := i.restrictScalars L) (dim.trans h.symm)).mp hi
    exact ⟨LinearEquiv.ofBijective i ⟨hi, hs⟩⟩
  refine ⟨⟨dim_of_full, ?_⟩, ?_⟩
  · intro h
    obtain ⟨u⟩ := equiv h
    have : Module.Finite B (Module.End B V) := Module.Finite.equiv (e.trans u.conj)
    have : IsArtinian B (Module.End B V) := inferInstance
    have surj := IsArtinian.surjective_of_injective_endomorphism
      (H.comp u.conj.symm.toLinearMap) (hH.comp u.conj.symm.injective)
    apply hsurj.mp
    intro T
    obtain ⟨z, hz⟩ := surj T
    exact ⟨e.symm (u.conj.symm z), hz⟩
  · intro h
    obtain ⟨u⟩ := equiv (dim_of_full h)
    refine ⟨u.restrictScalars L, fun a m x => ?_⟩
    exact (u.map_smul (a ⊗ₜ[ℚ] m) x).trans (act a m (u x))

end Langlands.Shimura.PEL.KottwitzPointCount
