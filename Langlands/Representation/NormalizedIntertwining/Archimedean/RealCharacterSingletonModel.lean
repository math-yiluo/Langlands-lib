import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonFrobeniusComparison
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonPrincipalSeries
import Langlands.Representation.Archimedean.RealCharacterCrossing

/-!
# Real character lists as singleton block inductions

The scalar standard module of a list of real characters is the singleton block
induction of those determinant characters with zero additional twist.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape RealBlockFrobeniusMap RealBlockMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private theorem isSmoothCharacter_realCharacter (d : RealCharacterData) :
    GLOneBlock.IsSmoothCharacter (fun a => (d.character a : ℂ)) :=
  GLOneBlock.isSmoothCharacter_real _ (Units.continuous_val.comp d.character.continuous)
    (by simp) (by intro a b; simp)

/-- The singleton blocks of the determinant characters in a real character list. -/
def realCharacterBlocks (d : Fin n → RealCharacterData) : Blocks ℝ (singletons n) :=
  fun i => GLOneBlock.characterBlock (isSmoothCharacter_realCharacter (d i))

theorem realCharacterBlocks_isIrreducibleAdmissible (d : Fin n → RealCharacterData) (i : Fin n) :
    (realCharacterBlocks d i).IsIrreducibleAdmissible :=
  GLOneBlock.isIrreducibleAdmissible_characterBlock (isSmoothCharacter_realCharacter (d i))

theorem realCharacterBlocks_apply (d : Fin n → RealCharacterData)
    (i : Fin n) (v : (realCharacterBlocks d i).KFinite) (g : Langlands.GeneralLinear 1 ℝ) :
    v.val g = (realSingletonChar d i g : ℂ) * v.val 1 :=
  GLOneBlock.characterBlock_apply (isSmoothCharacter_realCharacter (d i)) v g

theorem realCharacterBlocks_character_mem (d : Fin n → RealCharacterData) (i : Fin n) :
    (fun g => (realSingletonChar d i g : ℂ)) ∈ (realCharacterBlocks d i).space :=
  Submodule.mem_span_singleton_self _

private theorem singletonTwistedCharacter_zero_eq_realPositionCharacter
    (d : Fin n → RealCharacterData) :
    singletonTwistedCharacter (realSingletonChar d) 0 =
      realPositionCharacter ((List.ofFn d).map RealBlock.character) := by
  funext k a
  by_cases hk : k < n
  · have hpos := RealJacquetFrobenius.realPositionCharacter_map_character
      (List.ofFn d) k (by simpa using hk) a
    rw [hpos, List.getElem_ofFn, singletonTwistedCharacter, dite_eq_left hk]
    simp [singletonCoordinateWeight, realSingletonChar, GeneralLinear.scalar,
      Matrix.GeneralLinearGroup.det_scalar]
  · rw [singletonTwistedCharacter, dite_eq_right hk]
    exact (RealCharacterCrossing.realPositionCharacter_map_character_of_le
      (List.ofFn d) k (by simpa using Nat.le_of_not_gt hk) a).symm

/-- The compact-finite carriers coincide in the scalar standard and singleton models. -/
theorem realCharacterBlocks_inducedKFinite_zero (d : Fin n → RealCharacterData) :
    inducedKFinite (realCharacterBlocks d) 0 =
      kFiniteFunctions (realStandardModule n ((List.ofFn d).map RealBlock.character))
        (unitaryCompact ℝ n) := by
  rw [inducedKFinite_singletons_eq_principalSeries (realSingletonChar d)
      (realCharacterBlocks_apply d) (realCharacterBlocks_character_mem d),
    singletonTwistedCharacter_zero_eq_realPositionCharacter,
    RealStrictCharacterLanglandsQuotient.realStandardModule_eq]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨a, rfl⟩

/-- For a real character list, the compact comparison between the integral and the
Frobenius map determines their value at every group argument. -/
theorem realCharacterBlocks_adjacentIntegral_value_eq_blockFrobMap {i j : Fin n}
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℝ)
    (d : Fin n → RealCharacterData) {u : ℂ} (hu₀ : u = (d i).exponent - (d j).exponent)
    (hu : 0 < u.re) {ε : ℕ} (hε : ε < 2) {σ : ℂ}
    (h : IsBlockFrobData n ((List.ofFn d).map RealBlock.character)
      ((List.ofFn fun k => d (Equiv.swap i j k)).map RealBlock.character)
      i.val (ε : ℤ) σ (genericMultiplier u (ε : ℤ)))
    (f : kFiniteFunctions (realStandardModule n ((List.ofFn d).map RealBlock.character))
      (unitaryCompact ℝ n))
    {A} (hA : IsIntertwiningIntegral (B := singletons n) μ (Equiv.swap i j) (realCharacterBlocks d) 0 A) :
    (A.val (⟨f.val, by rw [realCharacterBlocks_inducedKFinite_zero]; exact f.property⟩ :
      inducedKFinite (realCharacterBlocks d) 0)).val =
      realCharacterSwapScalar μ ε u • (blockFrobMap h f).val := by
  let e (k : Fin n) := d (Equiv.swap i j k)
  let ff : inducedKFinite (realCharacterBlocks d) 0 :=
    ⟨f.val, by rw [realCharacterBlocks_inducedKFinite_zero]; exact f.property⟩
  have htarget :
      inducedKFinite (permutedBlocks (B := singletons n) (Equiv.swap i j) (realCharacterBlocks d))
        (permutedParameter (B := singletons n) (Equiv.swap i j) 0) =
        kFiniteFunctions (realStandardModule n ((List.ofFn e).map RealBlock.character))
          (unitaryCompact ℝ n) :=
    realCharacterBlocks_inducedKFinite_zero e
  let Af : Langlands.GeneralLinear n ℝ → ℂ := (A.val ff).val
  have hAf : Af ∈ inducedKFinite
      (permutedBlocks (B := singletons n) (Equiv.swap i j) (realCharacterBlocks d))
      (permutedParameter (B := singletons n) (Equiv.swap i j) 0) := (A.val ff).property
  rw [htarget] at hAf
  let χ := realPositionCharacter ((List.ofFn e).map RealBlock.character)
  have hsub := realStandardModule_le_principalSeries n ((List.ofFn e).map RealBlock.character)
  have hG : realCharacterSwapScalar μ ε u • (blockFrobMap h f).val ∈ principalSeries ℝ n χ :=
    (principalSeries ℝ n χ).smul_mem _ (hsub (blockFrobMap h f).property.1)
  change Af = _
  apply eq_of_eqOn_unitaryCompact_of_mem_principalSeries (hsub hAf.1) hG
  intro g hg
  exact real_adjacentIntegral_value_eq_blockFrobMap_on_compact hij μ d
    (realCharacterBlocks_apply d) 0 (by simpa using hu₀) hu hε h f ff.property hA g hg

end Langlands.NormalizedIntertwining.Archimedean
