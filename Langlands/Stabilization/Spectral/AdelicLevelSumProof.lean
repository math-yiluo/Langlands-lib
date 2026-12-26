import Langlands.Stabilization.Spectral.AdelicLevelSum
import Langlands.Stabilization.Spectral.AdelicTypeLevelProof
import Langlands.Stabilization.Spectral.AdelicUnitSumProof
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Summation with a finite list of indices at each level -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w u

namespace AdelicSpectrum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)}
  {I : Type w} {J : Type u} {S : AdelicSpectrum.{v,w} D K ram I}
  {N : AdelicSpectralNorms D}
  {E : Finset (FinitePlace F) → Finset J} {a : J → I → ℂ} {z : J → ℂ}

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- At a smaller level than required by the summand there are no contributing
constituents, so the label finiteness conditions are vacuous there. -/
theorem of_atRam {b : I → ℂ} {W : Finset (FinitePlace F)}
    (ha : (S.atRam W).IsSemiFinite N b)
    (h : ∀ V, ram ⊆ V → ∀ i, b i ≠ 0 → (S.rep i).UnramifiedOff K V → W ⊆ V) :
    S.IsSemiFinite N b := by
  refine ⟨ha.hermitian, ha.real_bound, ?_, ?_, ha.finite_at_types, ha.absolute⟩
  · intro V hV b' hb T P hP
    by_cases hw : W ⊆ V
    · exact ha.finite_labels V (Finset.union_subset hV hw) b' hb T P hP
    apply Set.finite_empty.subset
    rintro _ ⟨_, i, hi, _⟩
    obtain ⟨hu, _, hz⟩ := S.part_ne_zero.mp hi
    exact (hw (h V hV i hz hu.1)).elim
  · intro V hV ν c T
    by_cases hw : W ⊆ V
    · exact ha.finite_at_label V (Finset.union_subset hV hw) ν c T
    apply Set.finite_empty.subset
    rintro i ⟨hi, _⟩
    obtain ⟨hu, _, hz⟩ := S.part_ne_zero.mp hi
    exact (hw (h V hV i hz hu.1)).elim

private theorem weighted_witness {i : I} (hi : weightedFamily z a i ≠ 0) : ∃ j, a j i ≠ 0 := by
  by_contra! h
  exact hi (by simp [weightedFamily, h])

omit [IsAffineHom G.X.hom] in
private theorem weighted_parts (z : J → ℂ)
    (h : ∀ j i, a j i ≠ 0 → (S.rep i).UnramifiedOff K V → j ∈ E V)
    (ν : InfChar) (c : K.Character V) : S.part (weightedFamily z a) V ν c =
      ∑ j ∈ E V, z j • S.part (a j) V ν c := by
  funext i
  rw [Finset.sum_apply]
  by_cases hi : (S.rep i).HasSphericalLabel K V c
  · by_cases he : S.infinitesimal i = ν
    · simp only [part, infinitesimalPart, Set.indicator_apply, Set.mem_ofPred_eq, hi, he,
        ↓reduceIte, weightedFamily, Pi.smul_apply, smul_eq_mul]
      apply tsum_eq_sum
      intro j hj
      have hz : a j i = 0 := Classical.byContradiction fun hn => hj (h j i hn hi.1)
      rw [hz, mul_zero]
    · simp [part, infinitesimalPart, Set.indicator_apply, he]
  · simp [part, hi]

private theorem term_hasSum {b : I → ℂ} (hb : S.IsSemiFinite N b) (ν : InfChar)
    (f : D.Test) : HasSum (fun i => S.infinitesimalPart b ν i * (S.rep i).character f)
      (S.traceAt b ν f) := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  apply Summable.hasSum
  apply summable_of_hasFiniteSupport
  apply (hb.finite_at_types ν T).subset
  intro i hi
  obtain ⟨hp, hn⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
  obtain ⟨he, hnz⟩ := S.infinitesimalPart_ne_zero.mp hp
  exact ⟨hnz, he, f, ht, hn⟩

private theorem weighted_at_test (z : J → ℂ) (ha : ∀ j, S.IsSemiFinite N (a j))
    (h : ∀ j i, a j i ≠ 0 → (S.rep i).UnramifiedOff K V → j ∈ E V)
    {f : D.Test} (hf : IsUnitOff K.L V f.val) :
    (∀ j ∉ E V, S.trace (a j) f = 0) ∧
    (∀ ν, S.traceAt (weightedFamily z a) ν f = ∑ j ∈ E V, z j * S.traceAt (a j) ν f) ∧
    HasSum (fun ν => S.traceAt (weightedFamily z a) ν f) (∑ j ∈ E V, z j * S.trace (a j) f) := by
  have hu (i : I) (hi : (S.rep i).character f ≠ 0) : (S.rep i).UnramifiedOff K V := by
    apply (S.rep i).unramified_of_integrated_ne_zero hf
    intro hz
    have h0 : (S.rep i).integrated f = (0 : ℂ) • (S.rep i).integrated f := by rwa [zero_smul]
    exact hi (((S.rep i).character_of_integrated_smul h0).trans (zero_mul _))
  have he (ν : InfChar) : S.traceAt (weightedFamily z a) ν f =
      ∑ j ∈ E V, z j * S.traceAt (a j) ν f := by
    refine HasSum.tsum_eq ?_
    apply (hasSum_sum (s := E V) fun j _ => (term_hasSum (ha j) ν f).mul_left (z j)).congr_fun
    intro i
    by_cases hn : (S.rep i).character f = 0
    · simp [hn]
    by_cases hi : S.infinitesimal i = ν
    · have hw : weightedFamily z a i = ∑ j ∈ E V, z j * a j i := by
        apply tsum_eq_sum
        intro j hj
        have hz : a j i = 0 := Classical.byContradiction fun hz => hj (h j i hz (hu i hn))
        rw [hz, mul_zero]
      simp only [infinitesimalPart, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte,
        hw, Finset.sum_mul, mul_assoc]
    · simp [infinitesimalPart, hi]
  refine ⟨?_, he, ?_⟩
  · intro j hj
    have hz (ν : InfChar) (i : I) : S.infinitesimalPart (a j) ν i * (S.rep i).character f = 0 := by
      by_contra hn
      obtain ⟨hk, hi⟩ := mul_ne_zero_iff.mp hn
      exact hj (h j i (S.infinitesimalPart_ne_zero.mp hk).2 (hu i hi))
    simp only [trace, traceAt, hz, tsum_zero]
  · obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
    exact (hasSum_sum (s := E V) fun j _ =>
      ((ha j).absolute T f ht).of_norm.hasSum.mul_left (z j)).congr_fun he

private theorem weighted_semi (z : J → ℂ) (ha : ∀ j, S.IsSemiFinite N (a j))
    (h : ∀ V, ram ⊆ V → ∀ j i, a j i ≠ 0 → (S.rep i).UnramifiedOff K V → j ∈ E V)
    (hr : ∀ T : TestTypes D.K, ∃ b : ℝ, 0 < b ∧ ∀ j i, a j i ≠ 0 →
      (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ b) :
    S.IsSemiFinite N (weightedFamily z a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj⟩ := weighted_witness hi
    exact (ha j).hermitian i hj
  · intro T
    obtain ⟨b, hb, hT⟩ := hr T
    refine ⟨b, hb, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := weighted_witness hi
    exact hT j i hj
  · intro V hV b hb L P hP
    apply ((E V).finite_toSet.biUnion fun j _ => (ha j).finite_labels V hV b hb L P hP).subset
    rintro s ⟨hs, i, hi, hl, hp⟩
    obtain ⟨hu, he, hz⟩ := S.part_ne_zero.mp hi
    obtain ⟨j, hj⟩ := weighted_witness hz
    exact Set.mem_iUnion₂.mpr ⟨j, h V hV j i hj hu.1, hs, i,
      S.part_ne_zero.mpr ⟨hu, he, hj⟩, hl, hp⟩
  · intro V hV ν c T
    apply ((E V).finite_toSet.biUnion fun j _ => (ha j).finite_at_label V hV ν c T).subset
    rintro i ⟨hi, ht⟩
    obtain ⟨hu, he, hz⟩ := S.part_ne_zero.mp hi
    obtain ⟨j, hj⟩ := weighted_witness hz
    exact Set.mem_iUnion₂.mpr ⟨j, h V hV j i hj hu.1, S.part_ne_zero.mpr ⟨hu, he, hj⟩, ht⟩
  · intro ν T
    obtain ⟨V, hV, _, hu⟩ := ((eventually_ge_atTop ram).and (adelicTypeLevel.{v} D K T)).exists
    apply ((E V).finite_toSet.biUnion fun j _ => (ha j).finite_at_types ν T).subset
    rintro i ⟨hi, he, ht⟩
    obtain ⟨j, hj⟩ := weighted_witness hi
    exact Set.mem_iUnion₂.mpr ⟨j, h V hV j i hj (hu _ ht), hj, he, ht⟩
  · intro _ f _
    have ht := (adelicUnitTest F G D K.L K.compact K.eventual (K.compact_outside ∅)).1 f
    obtain ⟨V, hV, hf⟩ := ((eventually_ge_atTop ram).and ht).exists
    exact (weighted_at_test z ha (h V hV) hf).2.2.summable.norm

end AdelicSpectrum

/-- Finite summation at each level gives all five semi-finiteness conditions. -/
theorem adelicLevelSum : AdelicLevelSumStatement.{v,w,u} := by
  intro F _ _ G _ _ _ D K ram I J S N r E z a ha he hu hr
  have hb (j : J) := AdelicSpectrum.of_atRam (ha j) (fun V hV => hu V hV j)
  have h (V) (hV : ram ⊆ V) := fun j i hz hi => (he V hV j).mpr (hu V hV j i hz hi)
  refine ⟨hb, AdelicSpectrum.weighted_semi z hb h hr, fun V hV => ⟨?_, ?_⟩⟩
  · exact AdelicSpectrum.weighted_parts z (h V hV)
  · intro f hf
    obtain ⟨h0, h1, h2⟩ := AdelicSpectrum.weighted_at_test z hb (h V hV) hf
    exact ⟨h0, h1, h2.tsum_eq⟩

end Langlands.Stabilization.Spectral
