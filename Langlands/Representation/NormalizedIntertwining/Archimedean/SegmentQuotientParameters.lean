import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations

/-! # Langlands parameter lists of segment quotients -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem antitone_segmentExponents (a : ℝ) (k : ℕ) :
    Antitone (fun j : Fin (k + 1) => a + k - (j : ℕ)) := by
  intro i j hij
  exact sub_le_sub_left (Nat.cast_le.mpr hij) _

/-- The decreasing determinant twists of a real discrete parameter give a
Langlands parameter list of its irreducible segment quotient. -/
theorem isRealLanglandsParameter_segmentQuotient
    {n d k : ℕ} {a : ℝ} {J : Block ℝ n} {δ : Block ℝ d}
    {p : RealBlock} {hd : 0 < d} {h : (k + 1) * d = n}
    (hδ : δ.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter δ [p])
    (hpunit : IsRealUnitaryDiscreteBlock p) (hJ : IsSegmentQuotient J δ k hd h a) :
    IsRealLanglandsParameter J (LeviTensor.realTwistedList (fun _ => p)
      (fun j : Fin (k + 1) => ((a + k - (j : ℕ) : ℝ) : ℂ))) := by
  let B := repeatedShape k d hd h
  let s : Fin B.length → ℂ := fun j => ((a + k - (j : ℕ) : ℝ) : ℂ)
  let ds := LeviTensor.realTwistedList (fun _ => p) s
  have hrank : ∀ i, p.rank = B.size i := fun _ => by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact hp.1
  have horder : IsRealLanglandsOrdered ds :=
    LeviTensor.isRealLanglandsOrdered_twistedList _ s (fun _ => hpunit.1)
      (antitone_segmentExponents a k)
  have hpositive : ∀ x : ComplexCharacterData, RealBlock.induced x ∈ ds → 0 < x.weight := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    cases p with
    | character p =>
      simp [RealComplexTwist.realBlockComplexTwist] at hi
    | induced p =>
      have he : RealComplexTwist.realBlockComplexTwist (s i) (.induced p) = .induced x := hi
      simp only [RealComplexTwist.realBlockComplexTwist, RealBlock.induced.injEq] at he
      rw [← he, characterOfParams_weight]
      exact hpunit.2
  obtain ⟨e, he⟩ := LeviTensor.exists_realInducedEquiv (B := B) (fun _ => δ) s
    (fun _ => p) (fun _ => hδ) (fun _ => hp) ds rfl
  obtain ⟨hJirr, q, hq, hqsurj⟩ := hJ
  have : Nontrivial J.KFinite := hJirr.1.1
  let hT := HarishChandraPair.coefficientIntertwinersComp ⟨e.toLinearMap, he⟩ ⟨q, hq⟩
  have hne : hT.1 ≠ 0 := LinearMap.ne_zero_of_surjective (hqsurj.comp e.surjective)
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT.2
  refine ⟨LeviTensor.realRank_twistedList (B := B) _ s hrank, horder, hpositive,
    hT.1, hne, ?_⟩
  refine ⟨fun u f => ?_, fun X f => ?_⟩
  · obtain ⟨hf, heq⟩ := (isRealStandardIntertwiner_id n ds).1 u f
    exact ⟨hf, (congrArg hT.1 heq).trans (hK ⟨_, u.2⟩ f)⟩
  · obtain ⟨hf, heq⟩ := (isRealStandardIntertwiner_id n ds).2 X f
    exact ⟨hf, (congrArg hT.1 heq).trans (hL (1 ⊗ₜ X) f)⟩

/-- The decreasing determinant twists of a complex discrete parameter give a
Langlands parameter list of its irreducible segment quotient. -/
theorem isComplexLanglandsParameter_segmentQuotient
    {n d k : ℕ} {a : ℝ} {J : Block ℂ n} {δ : Block ℂ d}
    {p : ComplexCharacterData} {hd : 0 < d} {h : (k + 1) * d = n}
    (hδ : δ.IsIrreducibleAdmissible) (hp : IsComplexLanglandsParameter δ [p])
    (hpunit : p.exponent.re = 0) (hJ : IsSegmentQuotient J δ k hd h a) :
    IsComplexLanglandsParameter J (LeviTensor.complexTwistedList (fun _ => p)
      (fun j : Fin (k + 1) => ((a + k - (j : ℕ) : ℝ) : ℂ))) := by
  let B := repeatedShape k d hd h
  let s : Fin B.length → ℂ := fun j => ((a + k - (j : ℕ) : ℝ) : ℂ)
  let ds := LeviTensor.complexTwistedList (fun _ => p) s
  have hd' : d = 1 := hp.1.symm
  have hsize : ∀ i, B.size i = 1 := fun _ => hd'
  have horder : IsComplexLanglandsOrdered ds :=
    LeviTensor.isComplexLanglandsOrdered_twistedList _ s (fun _ => hpunit)
      (antitone_segmentExponents a k)
  obtain ⟨e, he⟩ := LeviTensor.exists_complexInducedEquiv (B := B) (fun _ => δ) s
    (fun _ => p) (fun _ => hδ) (fun _ => hp) ds rfl
  obtain ⟨hJirr, q, hq, hqsurj⟩ := hJ
  have : Nontrivial J.KFinite := hJirr.1.1
  let hT := HarishChandraPair.coefficientIntertwinersComp ⟨e.toLinearMap, he⟩ ⟨q, hq⟩
  have hne : hT.1 ≠ 0 := LinearMap.ne_zero_of_surjective (hqsurj.comp e.surjective)
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT.2
  refine ⟨LeviTensor.length_complexTwistedList (B := B) _ s hsize, horder, hT.1, hne, ?_⟩
  change IsComplexStandardIntertwining n J.gkRep J.gkLie ds hT.1
  simpa only [LinearMap.comp_id] using
    (isComplexStandardIntertwining_id n ds).comp hT.1 hK (fun X => hL (1 ⊗ₜ X))

end Langlands.NormalizedIntertwining.Archimedean
