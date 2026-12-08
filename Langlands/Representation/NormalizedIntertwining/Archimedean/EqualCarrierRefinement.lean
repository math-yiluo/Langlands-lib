import Langlands.Representation.NormalizedIntertwining.Archimedean.EqualCarrierPullback
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding

/-!
# Refinement of normalized operators on equal scalar function models

For a block refinement realized by equality of scalar function models, both intertwining
integrals use the same signed Weyl representative and the same matrix-entry measure.
When the scalar normalizing factors also agree, restricting a regular fine presentation
produces a regular coarse presentation with the corresponding value.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric MeasureTheory

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {C : BlockRefinement B}
  {σ : Equiv.Perm (Fin B.length)}

/-- The diagonal parameter changes agree before and after refining the inducing blocks. -/
theorem singletonParameter_refinedParameter_sub (v : ∀ i, Fin (C i).length → ℝ)
    (s t : Fin B.length → ℂ) :
    singletonParameter (B.flatten C) (refinedParameter B C v s - refinedParameter B C v t) =
      singletonParameter B (s - t) := by
  funext p
  obtain ⟨⟨j, a⟩, rfl⟩ := (B.flatten C).indexEquiv.surjective p
  obtain ⟨q, rfl⟩ := (B.flattenBlockEquiv C).surjective j
  obtain ⟨b, hb⟩ := (finCongr (B.flatten_size_flattenBlockEquiv C q).symm).surjective a
  change Fin.cast (B.flatten_size_flattenBlockEquiv C q).symm b = a at hb
  subst a
  change (refinedParameter B C v s - refinedParameter B C v t)
      ((B.flatten C).coordinateBlock ((B.flatten C).index (B.flattenBlockEquiv C q)
        (Fin.cast (B.flatten_size_flattenBlockEquiv C q).symm b))) =
    (s - t) (B.coordinateBlock ((B.flatten C).index (B.flattenBlockEquiv C q)
      (Fin.cast (B.flatten_size_flattenBlockEquiv C q).symm b)))
  rw [LeviTensor.coordinateBlock_index, ← B.index_index_eq_flatten C q b,
    LeviTensor.coordinateBlock_index]
  simp only [Pi.sub_apply, refinedParameter, Equiv.symm_apply_apply]
  ring

/-- Refinement and permutation preserve the diagonal parameter changes on the target. -/
theorem singletonParameter_permuted_refinedParameter_sub
    (v : ∀ i, Fin (C i).length → ℝ) (s t : Fin B.length → ℂ) :
    singletonParameter (permutedShape (B.flatten C) (refinedPermutation B C σ))
        (permutedParameter (refinedPermutation B C σ) (refinedParameter B C v s) -
          permutedParameter (refinedPermutation B C σ) (refinedParameter B C v t)) =
      singletonParameter (permutedShape B σ) (permutedParameter σ s - permutedParameter σ t) := by
  change singletonParameter (permutedShape (B.flatten C) (refinedPermutation B C σ))
      (permutedParameter (refinedPermutation B C σ) (refinedParameter B C v s -
        refinedParameter B C v t)) =
    singletonParameter (permutedShape B σ) (permutedParameter σ (s - t))
  rw [← permutedParameter_singletonParameter, ← permutedParameter_singletonParameter,
    singletonParameter_refinedParameter_sub, singletonPermutation, singletonPermutation,
    refined_blockPermutation]

/-- The source and target inductions agree as spaces of scalar functions under refinement. -/
def RefinementCarrierEqualities (B : BlockShape N) (C : BlockRefinement B)
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B) (δ : Blocks F (B.flatten C))
    (v : ∀ i, Fin (C i).length → ℝ) : Prop :=
  ∀ s : Fin B.length → ℂ,
    let t := refinedParameter B C v s
    let τ := refinedPermutation B C σ
    (inducedKFinite π s = inducedKFinite δ t) ∧
      (inducedKFinite (permutedBlocks τ δ) (permutedParameter τ t) =
        inducedKFinite (permutedBlocks σ π) (permutedParameter σ s))

variable {π : Blocks F B} {δ : Blocks F (B.flatten C)} {v : ∀ i, Fin (C i).length → ℝ}

private theorem differentiable_refinedParameter : Differentiable ℂ (refinedParameter B C v) := by
  apply differentiable_pi.mpr
  intro k
  exact (differentiable_apply ((B.flattenBlockEquiv C).symm k).1).add_const _

/-- A convergent fine presentation induces a convergent coarse presentation on equal carriers. -/
theorem exists_unnormalizedPresentation_of_equal_carrier_refinement [MeasurableSpace F]
    (S : ParameterSystem F) (a : Fˣ) (h : RefinementCarrierEqualities B C σ π δ v)
    (hδ : ∀ i, IsAdmissibleGKModule (δ i).gkRep)
    (P : MeromorphicFamily δ (permutedBlocks (refinedPermutation B C σ) δ) id
      (permutedParameter (refinedPermutation B C σ)))
    (hP : IsUnnormalizedPresentation (S.selfDualMeasure a) (refinedPermutation B C σ) δ P) :
    ∃ Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation (S.selfDualMeasure a) σ π Q ∧
        Q.den = P.den ∘ refinedParameter B C v ∧
        ∀ s, Q.num s = (P.num (refinedParameter B C v s)).of_equal_carriers (h s).1 (h s).2 := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨c', hc'⟩ := exists_refinedChamber_bound B C σ v c
  have hden : ∃ t, P.den (refinedParameter B C v t) ≠ 0 := by
    obtain ⟨t, ht⟩ := inversionCone_nonempty σ c'
    exact ⟨t, (hc _ (hc' t ht)).1⟩
  obtain ⟨Q, hQ, hQnum⟩ := P.exists_pullback_of_equal_carriers (refinedParameter B C v)
    differentiable_refinedParameter (fun i => hδ _) (fun t => (h t).1) (fun t => (h t).2)
    (fun t => (singletonParameter_refinedParameter_sub v t 0).symm)
    (fun t => singletonParameter_permuted_refinedParameter_sub (σ := σ) v t 0) hden
  have hvalue (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
      (Q.value s |>.val f).val =
        ((P.value (refinedParameter B C v s)).val (inducedCarrierEquiv (h s).1 f)).val := by
    simp only [MeromorphicFamily.value, hQ, Function.comp_apply, hQnum,
      InducedMap.of_equal_carriers, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, SetLike.val_smul, inducedCarrierEquiv_apply_coe]
    rfl
  refine ⟨Q, ⟨c', fun s hs => ?_⟩, hQ, hQnum⟩
  obtain ⟨hPs, hA⟩ := hc (refinedParameter B C v s) (hc' s hs)
  refine ⟨by simpa only [MeromorphicFamily.IsRegularAt, hQ, Function.comp_apply] using hPs,
    fun f g => ?_⟩
  have he := intertwiningIntegral_refinedPermutation B C σ (S.selfDualMeasure a).measure f.val g
  obtain ⟨hi, hv⟩ := hA (inducedCarrierEquiv (h s).1 f) g
  exact ⟨he.1.mp hi, he.2.symm.trans (hv.trans (congrFun (hvalue s f) g).symm)⟩

/-- Transport a fine normalized value across a refinement with equal carriers and scalar factors. -/
theorem IsNormalizedValue.of_equal_carrier_refinement [MeasurableSpace F]
    (S : ParameterSystem F) (a : Fˣ) (h : RefinementCarrierEqualities B C σ π δ v)
    (hδ : ∀ i, IsAdmissibleGKModule (δ i).gkRep)
    (hpar : ∀ ds, IsBlockParameters S δ ds → ∃ dss, IsBlockParameters S π dss ∧
      ∀ t, normalizingNumerator S (refinedPermutation B C σ) ds (refinedParameter B C v t) =
          normalizingNumerator S σ dss t ∧
        normalizingDenominator S (refinedPermutation B C σ) ds a (refinedParameter B C v t) =
          normalizingDenominator S σ dss a t)
    {s : Fin B.length → ℂ}
    {A : InducedMap δ (refinedParameter B C v s) (permutedBlocks (refinedPermutation B C σ) δ)
      (permutedParameter (refinedPermutation B C σ) (refinedParameter B C v s))}
    (hA : IsNormalizedValue S a (refinedPermutation B C σ) δ (refinedParameter B C v s) A) :
    IsNormalizedValue S a σ π s (A.of_equal_carriers (h s).1 (h s).2) := by
  obtain ⟨P, ⟨ds, U, hds, hU, hP⟩, hPs, rfl⟩ := hA
  obtain ⟨dss, hdss, hscalar⟩ := hpar ds hds
  obtain ⟨V, hV, hVden, hVnum⟩ := exists_unnormalizedPresentation_of_equal_carrier_refinement
    S a h hδ U hU
  obtain ⟨Q, hQden, hQnum⟩ := P.exists_pullback_of_equal_carriers (refinedParameter B C v)
    differentiable_refinedParameter (fun i => hδ _) (fun t => (h t).1) (fun t => (h t).2)
    (fun t => (singletonParameter_refinedParameter_sub v t 0).symm)
    (fun t => singletonParameter_permuted_refinedParameter_sub (σ := σ) v t 0) ⟨s, hPs⟩
  refine ⟨Q, ⟨dss, V, hdss, hV, fun t => ?_⟩,
    by simpa only [MeromorphicFamily.IsRegularAt, hQden, Function.comp_apply] using hPs, ?_⟩
  · rw [hVden, hQden, Function.comp_apply, Function.comp_apply, hVnum, hQnum,
      ← (hscalar t).1, ← (hscalar t).2]
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    let z := refinedParameter B C v t
    let x := inducedCarrierEquiv (h t).1 f
    let E := inducedCarrierEquiv (h t).2
    let b := normalizingNumerator S (refinedPermutation B C σ) ds z * U.den z
    let d := P.den z * normalizingDenominator S (refinedPermutation B C σ) ds a z
    change b • E ((P.num z).val x) = d • E ((U.num z).val x)
    rw [← E.map_smul b ((P.num z).val x), ← E.map_smul d ((U.num z).val x)]
    exact congrArg (fun A => E (A.val x)) (hP z)
  · apply Subtype.ext
    apply LinearMap.ext
    intro f
    simp only [MeromorphicFamily.value, hQden, Function.comp_apply, hQnum,
      InducedMap.of_equal_carriers, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
