import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInnerQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedCoefficientIntegralComparison
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedFamily
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntegralPullback
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientCoefficientSource
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntegralComparison
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealization

/-! # The standard integral comparison for discrete-series segment quotients -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Geometric LeviTensor Stages

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

private theorem range_of_segmentReversal_retarget
    (c : Fˣ) {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}
    {J : Blocks F (segmentBlockShape n k)} {ψ : ∀ i, Fin (k i + 1) → ℂ}
    {T : ∀ i, (J i).KFinite →ₗ[ℂ]
      inducedKFinite (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i))}
    (hT : ∀ i, T i ∈ HarishChandraPair.coefficientIntertwiners (J i).gkRep (J i).gkLie
      (inducedRep (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i)))
      (inducedLie (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i))))
    {A : BlockShape (∑ i, (k i + 1) * (n i + 1))}
    {w : Equiv.Perm (Fin A.length)} {ρ : Blocks F A} {a : (Fin m → ℂ) → Fin A.length → ℂ}
    (hA : segmentShape n k = A) (hw : HEq (segmentReversal k) w)
    (hρ : HEq (segmentBlocks k π) ρ) (ha : HEq (segParam ψ) a)
    (E₁ : ∀ t : Fin m → ℂ, InducedMap J t (permutedBlocks w ρ) (permutedParameter w (a t)))
    (h₁ : ∀ t f, ((E₁ t).1 f).val = ((segE T hT t).1 f).val)
    (hrange : ∀ t P, IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
        (segmentBlocks k π)) (segParam ψ)) t P →
        LinearMap.range (segE T hT t).1 = LinearMap.range P.1) :
    ∀ t P, IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S c w ρ) a) t P →
      LinearMap.range (E₁ t).1 = LinearMap.range P.1 := by
  cases hA
  cases hw
  cases hρ
  cases ha
  intro t P hP
  have he : (E₁ t).1 = (segE T hT t).1 :=
    LinearMap.ext fun f => Subtype.ext (h₁ t f)
  rw [he]
  exact hrange t P hP

variable [BorelSpace F]

set_option maxHeartbeats 1800000 in
/-- The convergence-chamber identity for segment quotients follows from the
strict-order Langlands quotient-image assertion and uniqueness of the discrete
series parameters up to order. -/
theorem segmentQuotientIntegralComparisonFor_of_strict
    (hL : StrictLanglandsQuotientImageFor F S)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hPairL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hPairE : ∀ (c : Fˣ) (xs xs' ys ys' : List S.Param), xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    (hperm : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ t : ℝ, IsDiscreteSeriesBlock S b t) →
      ∀ ds es, S.IsParameter b ds → S.IsParameter b es → ds.Perm es)
    (compactFactor : ∀ d : ℕ, CompactFactor F d) :
    SegmentQuotientIntegralComparisonFor F S := by
  intro c m n k π hπ x J hJ τ w'
  let ψ (i : Fin m) (j : Fin (k i + 1)) := ((x i + k i - (j : ℕ) : ℝ) : ℂ)
  have himage := fun i => DiscreteSeriesInnerQuotientFor.exists_normalizedValue_isIsomorphicToRange
    (discreteSeriesInnerQuotientFor_of_strict hL) c n k π hπ x J hJ i (ψ i) (fun _ => rfl)
  choose A hA hIso using himage
  choose P hP hReg hPA using hA
  choose T hT hTi hTr using hIso
  have hrange₀ : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1 :=
    fun i => (hTr i).trans (congrArg (fun A => LinearMap.range A.val) (hPA i))
  have hrange : ∀ t P', IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
        (segmentBlocks k π)) (segParam ψ)) t P' →
      LinearMap.range (segE T hT t).1 = LinearMap.range P'.1 := by
    intro t P' hP'
    have hcross : ∀ R, IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
        (segmentBlocks k π) R → ∀ s,
          R.den s • (segCentredFamily (ψ := ψ) P hReg).num s =
          (segCentredFamily (ψ := ψ) P hReg).den s • R.num s :=
      fun R hR => normalizedPresentation_cross_eq_of_factors_eq S (hε c)
        (segment_normalizingFactors_eq S c hPairL (hPairE c)
          (fun i => hperm (π i) (hπ i).1 (hπ i).2))
        (segFamily_isNormalized S c P hP (segCenter ψ) (segCentred_ne (ψ := ψ) hReg)) hR
    have he := restrictedPresentation_value_eq (differentiable_segParam ψ)
      (segCentredFamily (ψ := ψ) P hReg) hcross (segCentredFamily_den_ne (ψ := ψ) P hReg t) hP'
    rw [he]
    exact segE_range (ψ := ψ) hT hTi P hReg hrange₀ t
  let B₀ := segmentBlockShape n k
  let C₀ := segmentRefinement n k
  let D₀ := B₀.flatten C₀
  let δ₀ (i : Fin m) : Blocks F (C₀ i) := fun _ => π i
  let v₀ := reversedSegmentOffset k x
  let κ := compactFactor (∑ i, (k i + 1) * (n i + 1))
  have hψ (i : Fin m) (a : Fin (k i + 1)) :
      permutedParameter (B := segRef n k i) Fin.revPerm (ψ i) a = (v₀ i a : ℂ) := by
    simp only [permutedParameter, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, ψ, v₀,
      reversedSegmentOffset]
  obtain ⟨M, hM, hMi, hMval⟩ :=
    exists_segmentQuotientCoefficientMaps n k π J ψ T hT x hψ hTi
  let D₁ := refinementCoefficientMap J C₀ δ₀ v₀ M hM κ
  have hD₁ (t : Fin m → ℂ) (f : inducedKFinite J t) :
      ((segE T hT t).1 f).val = ((D₁ t).1 f).val :=
    segE_eq_refinementCoefficientMap n k π J ψ T hT C₀ δ₀ v₀ M hM κ hMval t f
  have hα : HEq (flattenedBlocks (S := C₀) δ₀) (reversedSegmentBlocks n k w' π) :=
    (reversedSegmentBlocks_heq n k w' π).symm
  have hparam (t : Fin m → ℂ) :
      HEq (refinedParameter B₀ C₀ v₀ t) (reversedQuotientSegmentParameter n k x w' t) :=
    heq_of_eq (reversedQuotientSegmentParameter_eq_refinedParameter n k x w' t).symm
  obtain ⟨E₁, e₁, hE₁inj, he₁, hE₁⟩ := exists_refinementCoefficientMaps_of_eq J C₀ δ₀ v₀ M hM κ
    (id : (Fin m → ℂ) → Fin m → ℂ) (reversedSegmentShape_eq n k w').symm hα hparam hMi
  have hsource (t : Fin m → ℂ) (f : inducedKFinite J t) : ((E₁ t).1 f).val = ((D₁ t).1 f).val :=
    (hE₁ t f).trans (refinementCoefficientMap_apply_coe J C₀ δ₀ v₀ M hM κ t f).symm
  let μ := S.selfDualMeasure c
  have hδ₀ (i : Fin m) (j : Fin (C₀ i).length) : (δ₀ i j).IsIrreducibleAdmissible := (hπ i).1
  have hpull : HasRefinementCoefficientIntegralPullback J C₀ δ₀ v₀ M hM κ τ μ :=
    exists_refinementForwardIntegralPullback J C₀ δ₀ v₀ κ τ μ M hM (fun i => (hJ i).1) hδ₀ hMi
  obtain ⟨D₂, d₂, hd₂, hD₂inj, hI⟩ :=
    exists_refinementCoefficientIntegralComparison J C₀ δ₀ v₀ M hM κ τ μ hpull
      (fun i => (hJ i).1) hδ₀ hMi (permutedFlatten_blocks_heq C₀ δ₀ τ)
      (permutedFlatten_parameter_heq C₀ v₀ τ)
  obtain ⟨E₂, e₂, he₂, hE₂inj, hI'⟩ := exists_segmentQuotientIntegralComparison_of_refinement
    n k x τ w' π J μ E₁ D₁ hsource D₂ d₂ hd₂ hD₂inj hI
  refine ⟨E₁, E₂, e₁, e₂, he₁, he₂, hE₁inj, hE₂inj, ?_, hI'⟩
  let S₀ := segmentShape n k
  let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
  let ρ := permutedBlocks w' (permutedBlocks w'⁻¹ (segmentBlocks k π))
  let lam (t : Fin m → ℂ) := permutedParameter (B := permutedShape S₀ w'⁻¹) w'
    (permutedParameter (B := S₀) w'⁻¹
      (segmentParameter k (fun i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ))))
  have hB : S₀ = S₂ := permutedShape_permutedShape_inv S₀ w'
  have hρ : HEq (segmentBlocks k π) ρ := permutedBlocks_permutedBlocks_inv_heq (segmentBlocks k π) w'
  have hlam : HEq (segParam ψ) lam := heq_of_eq (funext fun t => funext fun j => by
    change segParam ψ t j =
      segmentParameter k (fun i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) (w' (w'.symm j))
    rw [Equiv.apply_symm_apply]
    simp only [segParam, segmentParameter, ψ, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring)
  exact range_of_segmentReversal_retarget S c hT hB HEq.rfl hρ hlam E₁
    (fun t f => (hsource t f).trans (hD₁ t f).symm) hrange

end Langlands.NormalizedIntertwining.Archimedean
