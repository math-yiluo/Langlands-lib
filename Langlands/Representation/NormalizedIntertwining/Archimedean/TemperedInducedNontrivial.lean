import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockwiseInducedEquivalence
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTemperedClosedConeHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexStandardClosedConeHolomorphy

/-!
# Nonzero induction of archimedean tempered blocks

The map of a tempered standard module to its irreducible Langlands quotient is an
equivalence. Blockwise induction carries these equivalences to the ambient functions.
The concatenated standard model has a nonzero K-finite vector at every parameter.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Induction of irreducible admissible tempered blocks has nontrivial K-finite functions
at every spectral parameter. -/
def TemperedInducedNontrivialFor {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ s : Fin B.length → ℂ, Nontrivial (inducedKFinite π s)

/-- The nonzero parameter map from a tempered complex standard module to its
irreducible admissible block is a Harish-Chandra module equivalence. -/
theorem exists_complexTemperedStandardBlockEquiv {n : ℕ} {π : Block ℂ n} {ds : List ComplexCharacterData}
    (hn : 0 < n) (hr : ds.length = n) (hπ : π.IsIrreducibleAdmissible)
    (hd : IsComplexLanglandsParameter π ds) (ht : ∀ x ∈ ds, x.exponent.re = 0) :
    ∃ E : (complexStandardBlock n ds hn hr).KFinite ≃ₗ[ℂ] π.KFinite,
      E.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (complexStandardBlock n ds hn hr).gkRep
        (complexStandardBlock n ds hn hr).gkLie π.gkRep π.gkLie := by
  obtain ⟨-, -, A, hA₀, hA⟩ := hd
  have hirr := complexTemperedStandardIrreducible n ds hr
    (fun x hx y hy => (ht x hx).trans (ht y hy).symm)
  have hAi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    rcases hirr.2 (LinearMap.ker A)
      (fun k v hv => by rw [LinearMap.mem_ker, hA.map_complexStandardRep, LinearMap.mem_ker.mp hv, map_zero])
      (fun X v hv => by rw [LinearMap.mem_ker, hA.map_complexStandardLie, LinearMap.mem_ker.mp hv, map_zero])
      with h | h
    · exact h
    · exact (hA₀ (LinearMap.ker_eq_top.mp h)).elim
  exact ⟨LinearEquiv.ofBijective A ⟨hAi, surjective_of_isComplexStandardIntertwining n hπ.1 hA hA₀⟩,
    HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨hA.map_complexStandardRep, hA.map_complexStandardLie⟩⟩

/-- Every parabolic induction of real irreducible admissible tempered blocks has a
nonzero K-finite function. -/
theorem real_temperedInducedNontrivial {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π i))
    (s : Fin B.length → ℂ) : Nontrivial (inducedKFinite π s) := by
  choose ds hds ht using fun i => (hπ i).2
  choose E hE using fun i => exists_realTemperedStandardBlockEquiv (hπ i).1 (hds i) (ht i)
  let e := inducedEquiv_of_blockwiseEquiv (realCompactFactor N) s E hE
  have hr (i : Fin B.length) : realRank (ds i) = B.size i := (hds i).1
  have h : Nontrivial (inducedKFinite (realStandardListBlocks B ds) s) := by
    rw [inducedKFinite_realStandardListBlocks ds s hr]
    exact realStandardNontrivial N _ (realRank_realTwistedFlatten ds s hr)
  exact e.toEquiv.nontrivial_congr.mp h

/-- Every parabolic induction of complex irreducible admissible tempered blocks has a
nonzero K-finite function. -/
theorem complex_temperedInducedNontrivial {N : ℕ} {B : BlockShape N} (π : Blocks ℂ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π i))
    (s : Fin B.length → ℂ) : Nontrivial (inducedKFinite π s) := by
  choose ds hds ht using fun i => (hπ i).2
  let d (i : Fin B.length) (j : Fin (B.size i)) : ComplexCharacterData :=
    (ds i).get (Fin.cast (hds i).1.symm j)
  have hlist (i : Fin B.length) : List.ofFn (d i) = ds i :=
    (List.ofFn_congr (hds i).1 (ds i).get).symm.trans (List.ofFn_get _)
  have hpar (i : Fin B.length) : IsComplexLanglandsParameter (π i) (List.ofFn (d i)) :=
    (hlist i).symm ▸ hds i
  choose E hE using fun i => exists_complexTemperedStandardBlockEquiv (B.positive i) List.length_ofFn
    (hπ i).1 (hpar i) (by rw [hlist]; exact ht i)
  let e := inducedEquiv_of_blockwiseEquiv (complexCompactFactor N) s E hE
  have h : Nontrivial (inducedKFinite (complexStandardListBlocks B d) s) := by
    rw [inducedKFinite_complexStandardListBlocks]
    exact complexStandardNontrivial N _ List.length_ofFn
  exact e.toEquiv.nontrivial_congr.mp h

/-- Tempered induction has nonzero compact-finite functions over both archimedean fields. -/
theorem archimedean_temperedInducedNontrivial :
    TemperedInducedNontrivialFor realParameterSystem ∧ TemperedInducedNontrivialFor complexParameterSystem :=
  ⟨fun _ _ => real_temperedInducedNontrivial, fun _ _ => complex_temperedInducedNontrivial⟩

/-- For real tempered inducing blocks, the normalized values are nonzero wherever the
cleared scalar denominator is nonzero for the inducing Langlands parameters. -/
theorem realTemperedValue_ne_zero_of_normalizingDenominator_ne_zero
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} (a : ℝˣ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π i))
    {σ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    (hden : ∀ ds, IsBlockParameters realParameterSystem π ds →
      normalizingDenominator realParameterSystem σ ds a s ≠ 0)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue realParameterSystem a σ π s A) : A ≠ 0 := by
  refine normalizedValue_ne_zero_of_inversionWeightMultipliers (realCompactFactor N)
    (realPairEpsilon_differentiable a) hden (exists_real_inversionWeightMultipliers s) (fun t => ?_) hA
  let _ := real_temperedInducedNontrivial π hπ t
  exact exists_ne 0

/-- Every regular normalized value for real tempered blocks is nonzero on the strict cone. -/
theorem realTemperedStrictNonvanishing : TemperedStrictNonvanishing realParameterSystem := by
  intro a N B π hπ σ s hs A hA
  refine realTemperedValue_ne_zero_of_normalizingDenominator_ne_zero a hπ (fun ds hds => ?_) hA
  have ht := realBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (realNormalizingFactors_ne_zero_of_tempered σ ds s ht.2).2 hs a

end Langlands.NormalizedIntertwining.Archimedean
