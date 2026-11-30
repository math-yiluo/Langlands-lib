import Langlands.Automorphic.GeneralLinearResidualIsobaricHeckeDataReductionStatement
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist

/-! # Proof that the Speh form of the residual Hecke data gives the isobaric form -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Unramified

/-- The Speh form of the residual spherical Hecke data implies the isobaric form. The
constituents are the classes of the determinant norm twists of the cuspidal realization, with
the twisted spectral presentations as attached systems. -/
theorem generalLinearResidualIsobaricHeckeDataReduction :
    GeneralLinearResidualIsobaricHeckeDataReductionStatement.{uV} := by
  intro hSpeh F _ _ _ r G hG P hP hnc
  obtain ⟨m, d, S, Q, hm, hrank, -, hQ⟩ := hSpeh F r P hP hnc
  let χ : Fin m → HeckeCharacter F := fun j =>
    HeckeCharacter.normPower F (((m : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))
  let c : Fin m → PositiveRankCuspidalClass F := fun j =>
    PositiveRankCuspidalClass.ofFixedRank (S.heckeDeterminantTwist (χ j)).isoClass
  let t : ∀ j, SpectralSystem (FinitePlace F) (c j).rank := fun j =>
    (Q.heckeDeterminantTwist (χ j)).spectralSystem
  have hsum : (∑ j, (c j).rank) = r + 1 := by
    simp only [c, PositiveRankCuspidalClass.rank_ofFixedRank, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hrank
  let s : SpectralSystem (FinitePlace F) (r + 1) :=
    { exceptional := SpectralSystem.familyExceptional t
      eigenvalues := fun p hp => Sym.cast hsum ((SpectralSystem.finiteSum t).eigenvalues p hp) }
  refine ⟨m, c, t, s, hm, hsum, ?_, ?_, ?_⟩
  · intro j
    exact ⟨S.heckeDeterminantTwist (χ j), Q.heckeDeterminantTwist (χ j), rfl, rfl⟩
  · exact Filter.Eventually.of_forall fun _ _ _ => rfl
  · intro p hp
    have hpQ : p ∉ Q.exceptional := fun h =>
      SpectralSystem.not_mem_exceptional t p hp ⟨0, by omega⟩
        (by classical exact Finset.mem_union_left _ h)
    obtain ⟨α, ψ, hα, hψ, hvals⟩ := hQ p hpQ
    refine ⟨ψ, hψ, fun i => ?_⟩
    rw [hvals]
    congr 1
    apply Sym.ext
    rw [hα]
    rfl

end Langlands.Automorphic.DiscreteHeckeIsolation
