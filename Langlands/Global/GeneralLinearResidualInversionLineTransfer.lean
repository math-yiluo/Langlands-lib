import Langlands.Global.GeneralLinearResidualInversionLineComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionDenominatorTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviNormalizedDescent

/-! # Strip estimates through archimedean Levi quotients -/
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.ComplexAnalysis BlockShape MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {σ : Equiv.Perm (Fin B.length)} {πt : Blocks F (singletons N)}
  {P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt) id
    (permutedParameter (singletonPermutation B σ))}
  {R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}

/-- In the compact picture the refined and block operators commute with fixed maps
on a right cone. The map on source vectors is surjective. -/
def IsSingletonFlatQuotient (P : MeromorphicFamily πt
    (permutedBlocks (singletonPermutation B σ) πt) id (permutedParameter (singletonPermutation B σ)))
    (R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∃ (L : inducedKFinite πt 0 →ₗ[ℂ] inducedKFinite π 0)
    (M : inducedKFinite (permutedBlocks (singletonPermutation B σ) πt) 0 →ₗ[ℂ]
      inducedKFinite (permutedBlocks σ π) 0) (A : ℝ), Function.Surjective L ∧
    ∀ t, (∀ ij ∈ permutationInversions B.length σ, A < (t ij.1 - t ij.2 : ℂ).re) →
      ∀ f, R.flatValue t (L f) = M (P.flatValue (singletonParameter B t) f)

/-- A common inversion parameter remains common on refining each block into coordinates. -/
theorem IsCommonInversionLine.singleton {s : ℂ → Fin B.length → ℂ}
    (hs : IsCommonInversionLine σ s) :
    IsCommonInversionLine (singletonPermutation B σ) (fun z => singletonParameter B (s z)) :=
  fun z ij hij => hs z (B.coordinateBlock ij.1, B.coordinateBlock ij.2)
    ((mem_singletonPermutation_inversions_iff B σ _ _).mp hij)

/-- Strip estimates pass through the fixed quotient maps by expanding the refined output. -/
theorem IsSingletonFlatQuotient.growth (hq : IsSingletonFlatQuotient (σ := σ) P R)
    (hadm : ∀ i, IsAdmissibleGKModule (πt i).gkRep)
    (hg : HasInversionLineGrowth (singletonPermutation B σ) πt P) :
    HasInversionLineGrowth σ π R := by
  obtain ⟨L, M, A, hL, h⟩ := hq
  intro s hs f k m
  obtain ⟨v, rfl⟩ := hL f
  obtain ⟨d, c, w, hc, he⟩ := hg.exists_sum (fun i => hadm ((singletonPermutation B σ)⁻¹ i))
    (hs.singleton (B := B)) v
  let E := chartEval k m ∘ₗ compactRestriction (π := permutedBlocks σ π) (s := 0)
  let x (i : Fin d) (z : ℂ) := c i z * E (M (w i))
  have hx (i : Fin d) (_ : i ∈ Finset.univ) : HasStripQuotientExtension (x i) :=
    (hc i).mul (.const _)
  refine (HasStripQuotientExtension.sum _ hx).congr A fun z hz => ?_
  have hz' := h (s z) (fun ij hij => by rwa [hs z ij hij]) v
  have hsum := congrArg (E ∘ₗ M) (he z)
  simp only [map_sum, map_smul, smul_eq_mul] at hsum
  exact hsum.symm.trans (congrArg E hz'.symm)

section Distribution
variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]
  {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
  {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}

/-- A Levi quotient from character blocks commutes with compact-picture transport. -/
theorem IsLeviQuotient.flatTransport_comm (hQ : IsLeviQuotient B π πt D c ν)
    (χ : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχ : ∀ p (v : (πt p).KFinite) g, v.val g = (χ p g : ℂ) * v.val 1)
    (hmem : ∀ p, (fun x => (χ p x : ℂ)) ∈ (πt p).space)
    (s t : Fin B.length → ℂ) (u v : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) (hv : v = singletonParameter B t)
    (f : inducedKFinite πt u) :
    hQ.toLinearMap t v hv (flatTransport (compactPictureParameterIndependenceFor F) πt u v f) =
      flatTransport (compactPictureParameterIndependenceFor F) π s t (hQ.toLinearMap s u hu f) := by
  have he : flatTransport (compactPictureParameterIndependenceFor F) πt u v f =
      borelFlatWeight.shift χ hχ hmem u v f := by
    apply compactRestriction_injective (π := πt) v
    rw [compactRestriction_flatTransport, FlatWeight.compactRestriction_shift]
  rw [he, hQ.toLinearMap_shift' χ hχ hmem s t u v hu hv]
  apply compactRestriction_injective (π := π) t
  rw [hQ.compactRestriction_shift, compactRestriction_flatTransport]

/-- Exchange of the Levi distribution with the convergent integral gives the fixed
quotient relation for arbitrary unnormalized presentations of the two operators. -/
theorem isSingletonFlatQuotient_of_majorants [MeasurableSpace F] [BorelSpace F]
    {μ : AdditiveHaarMeasure F} (hQ : IsLeviQuotient B π πt D c ν)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i)))
    (χ : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχ : ∀ p (v : (πt p).KFinite) g, v.val g = (χ p g : ℂ) * v.val 1)
    (hmem : ∀ p, (fun x => (χ p x : ℂ)) ∈ (πt p).space)
    (hmaj : HasLeviQuotientMajorants μ B σ πt)
    (hP : IsUnnormalizedPresentation μ (singletonPermutation B σ) πt P)
    (hR : IsUnnormalizedPresentation μ σ π R) : IsSingletonFlatQuotient (σ := σ) P R := by
  classical
  let τ := singletonPermutation B σ
  let p := singletonParameter B
  let q := permutedParameter (B := B) σ
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hR
  let d := Finset.univ.sup fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length
  have hd (j : ∀ i, Fin (r i)) : (leviWord B fun i => D i (j i)).length ≤ d :=
    Finset.le_sup (f := fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length)
      (Finset.mem_univ j)
  obtain ⟨e, he⟩ := hmaj d
  refine ⟨hQ.toLinearMap 0 0 rfl, hQ'.toLinearMap 0 0 rfl, max (max a b) e,
    hQ.toLinearMap_surjective 0 0 rfl, fun t ht f => ?_⟩
  have hP' := (ha (p t) (singletonParameter_cone B σ (fun ij hij =>
    ((le_max_left a b).trans (le_max_left _ _)).trans_lt (ht ij hij)))).2
  have hR' := (hb t fun ij hij =>
    ((le_max_right a b).trans (le_max_left _ _)).trans_lt (ht ij hij)).2
  let z := flatTransport (compactPictureParameterIndependenceFor F) πt 0 (p t) f
  let v := hQ.toLinearMap t (p t) rfl z
  let w := (P.value (p t)).val z
  have hbound := he t (fun ij hij => by
    rw [← Complex.sub_re]
    exact (le_max_right _ _).trans_lt (ht ij hij)) z.2
  have hw : (fun g => ∫ x : InversionCoordinates B σ → F,
      z.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
        ∂(Measure.pi fun _ => μ.measure)) = w.val := by
    funext g
    refine Eq.trans ?_ (hP' z g).2
    rw [weylRepresentative_singletonPermutation B σ F]
    exact (integral_inversionRadical_singletonPermutation B σ F μ.measure
      (fun y => z.val ((weylRepresentative F B σ)⁻¹ * y * g))).symm
  have hsm := hw.symm ▸ smooth_of_mem_inducedKFinite w
  have hval : (R.value t).val v = hQ'.toLinearMap (q t) _
      (permutedParameter_singletonParameter B σ t) w := by
    apply Subtype.ext
    funext g
    have hi := (leviDistributionTransform_intertwining μ.measure B σ D c ν hQ.finite hQ.skew
      (smooth_of_mem_inducedKFinite z) hsm hd hbound g).2
    rw [hw] at hi
    exact (hR' v g).2.symm.trans hi
  have hsrc := hQ.flatTransport_comm χ hχ hmem 0 t 0 (p t) rfl rfl f
  have htgt := hQ'.flatTransport_comm (fun i => χ (τ⁻¹ i)) (fun i => hχ (τ⁻¹ i))
    (fun i => hmem (τ⁻¹ i)) (q t) 0 _ 0 (permutedParameter_singletonParameter B σ t) rfl w
  let T := flatTransport (compactPictureParameterIndependenceFor F) (permutedBlocks σ π) (q t) 0
  exact (congrArg (T ∘ₗ (R.value t).val) hsrc.symm).trans ((congrArg T hval).trans htgt.symm)

end Distribution
open private isLeviQuotient_of_distributionQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.InversionDenominatorTransfer
attribute [local instance] compactMeasurableSpace compactBorelSpace

/-- Strip estimates for irreducible admissible blocks follow from those for their
principal series and the distributional quotient theorem. -/
theorem inversionLineGrowth_of_distributionQuotient [MeasurableSpace F] [BorelSpace F]
    (hprincipal : PrincipalSeriesDistributionQuotientFor F)
    (hind : InducedDistributionQuotientFor F)
    (hsmooth : ∀ η : Fˣ → ℂ, Continuous η → η 1 = 1 →
      (∀ a b, η (a * b) = η a * η b) → GLOneBlock.IsSmoothCharacter η)
    (hex : PrincipalSeriesPresentationExistenceFor F)
    {μ : AdditiveHaarMeasure F}
    (hg : ∀ (τ : Equiv.Perm (Fin N)) (ρ : Blocks F (singletons N)),
      (∀ i, (ρ i).IsIrreducibleAdmissible) → ∀ P, IsUnnormalizedPresentation μ τ ρ P →
        HasInversionLineGrowth τ ρ P)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hR : IsUnnormalizedPresentation μ σ π R) :
    HasInversionLineGrowth σ π R := by
  -- Realize the source and permuted target as in InversionDenominatorTransfer.
  choose χ hχ r D c ν hν hD hT hsurj using fun i => hprincipal (B.size i) (π i) (hπ i)
  let η (l : Fin N) : Fˣ → ℂ := χ (B.indexEquiv.symm l).1 (B.indexEquiv.symm l).2
  have hη (l : Fin N) : GLOneBlock.IsSmoothCharacter (η l) :=
    hsmooth _ (hχ _ _).1 (hχ _ _).2.1 (hχ _ _).2.2
  let πt : Blocks F (singletons N) := fun l => GLOneBlock.characterBlock (hη l)
  let τ := singletonPermutation B σ
  have hQ : IsLeviQuotient B π πt D c ν :=
    isLeviQuotient_of_distributionQuotient hind B π χ D c ν πt hχ hν hD hT hsurj fun _ => rfl
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
        (permutedBlocks τ πt : Blocks F (singletons N))
        (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
        (fun i => ν (σ⁻¹ i)) := by
    refine isLeviQuotient_of_distributionQuotient hind
      (permutedShape B σ) (permutedBlocks σ π) (fun i => χ (σ⁻¹ i))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
      (fun i => ν (σ⁻¹ i)) (permutedBlocks τ πt : Blocks F (singletons N))
      (fun i => hχ (σ⁻¹ i)) (fun i => hν (σ⁻¹ i)) (fun i => hD (σ⁻¹ i))
      (fun i => hT (σ⁻¹ i)) (fun i => hsurj (σ⁻¹ i)) ?_
    intro l
    change Submodule.span ℂ {(fun g : Langlands.GeneralLinear 1 F =>
      χ (B.coordinateBlock ((B.blockPermutation σ⁻¹)⁻¹ l))
        ((B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ l)).2 : ℕ)
        (Matrix.GeneralLinearGroup.det g))} = _
    rw [coordinateBlock_blockPermutation_inv, position_blockPermutation_inv]
    rfl
  let χt (l : Fin N) : Langlands.GeneralLinear 1 F →* ℂˣ :=
    detCharacterHom 1 (η l) (hη l).map_one (hη l).map_mul
  have hχt (l : Fin N) (v : (πt l).KFinite) (g : Langlands.GeneralLinear 1 F) :
      v.val g = (χt l g : ℂ) * v.val 1 :=
    GLOneBlock.characterBlock_apply (hη l) v g
  have hχtmem (l : Fin N) : (fun g => (χt l g : ℂ)) ∈ (πt l).space :=
    (GLOneBlock.detChar_mem_kFinite (hη l)).1
  have hχspan (l : Fin N) (f : Langlands.GeneralLinear 1 F → ℂ) (hf : f ∈ (πt l).KFinite) :
      ∃ b : ℂ, f = b • (fun g => (χt l g : ℂ)) := by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hf.1
    exact ⟨b, hb.symm⟩
  choose C α hC using fun l => (hη l).growth
  have hgrowth (a : Fin N → Fˣ) (l : Fin N) :
      ‖(χt l (singletonLevi F a l) : ℂ)‖ ≤ (∑ j, |C j|) * ‖(a l : F)‖ ^ α l := by
    have hdet : Matrix.GeneralLinearGroup.det (singletonLevi F a l) = a l :=
      Units.ext (by simp [GeneralLinear.scalar])
    change ‖η l (Matrix.GeneralLinearGroup.det (singletonLevi F a l))‖ ≤ _
    rw [hdet]
    have hle : C l ≤ ∑ j, |C j| := (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ l))
    exact (hC l (a l)).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))
  have hmaj := exists_integrable_leviSupMajorant
    MajorantIntegrability.intertwiningMajorantIntegrabilityFor μ B σ
    (π := πt) (fun l g => (χt l g : ℂ)) (fun l => by rw [map_one]; rfl) hχspan hgrowth
  have hπt : ∀ l, (πt l).IsIrreducibleAdmissible :=
    fun l => GLOneBlock.isIrreducibleAdmissible_characterBlock (hη l)
  obtain ⟨U, hU⟩ := hex μ N (singletons N) (fun _ => rfl) πt hπt τ
  have hflat := isSingletonFlatQuotient_of_majorants (σ := σ) (πt := πt) (π := π)
    (P := U) (R := R) hQ hQ' χt hχt hχtmem hmaj hU hR
  exact hflat.growth (fun i => (hπt i).2) (hg τ πt hπt U hU)

/-- Strip estimates for unnormalized archimedean block intertwiners over the reals. -/
theorem real_inversionLineGrowth {μ : AdditiveHaarMeasure ℝ} {π : Blocks ℝ B}
    {R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hR : IsUnnormalizedPresentation μ σ π R) :
    HasInversionLineGrowth σ π R :=
  inversionLineGrowth_of_distributionQuotient principalSeriesDistributionQuotient.1
    inducedDistributionQuotient.1 GLOneBlock.isSmoothCharacter_real
    principalSeriesPresentationExistence_real real_singleton_inversionLineGrowth hπ hR

/-- Strip estimates for unnormalized archimedean block intertwiners over the complexes. -/
theorem complex_inversionLineGrowth {μ : AdditiveHaarMeasure ℂ} {π : Blocks ℂ B}
    {R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hR : IsUnnormalizedPresentation μ σ π R) :
    HasInversionLineGrowth σ π R :=
  inversionLineGrowth_of_distributionQuotient principalSeriesDistributionQuotient.2
    inducedDistributionQuotient.2 GLOneBlock.isSmoothCharacter_complex
    principalSeriesPresentationExistence_complex complex_singleton_inversionLineGrowth hπ hR

end Langlands.NormalizedIntertwining.Archimedean
