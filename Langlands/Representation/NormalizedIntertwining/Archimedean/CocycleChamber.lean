import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleFactors
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-! # The common convergence chamber for length-additive composition -/

open Set

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear HarmonicAnalysis

/-- The spectral parameters whose real differences on all inversions exceed `c`. -/
def inversionChamber {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) : Set (Fin m → ℂ) :=
  {s | ∀ ij ∈ permutationInversions m σ, c < (s ij.1 - s ij.2).re}

theorem isOpen_inversionChamber {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    IsOpen (inversionChamber σ c) := by
  have he : inversionChamber σ c =
      ⋂ ij ∈ permutationInversions m σ, {s | c < (s ij.1 - s ij.2 : ℂ).re} := by
    ext s
    simp [inversionChamber]
  rw [he]
  exact isOpen_biInter_finset fun ij _ =>
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply ij.1).sub (continuous_apply ij.2)))

theorem inversionChamber_nonempty {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    (inversionChamber σ c).Nonempty := by
  let d := max c 0 + 1
  refine ⟨fun i => ((-(i.val : ℝ) * d : ℝ) : ℂ), ?_⟩
  intro ij hij
  have hij' := (mem_permutationInversions_iff m σ ij).mp hij
  have hstep : ij.1.val + 1 ≤ ij.2.val := hij'.1
  have hstep' : (ij.1.val : ℝ) + 1 ≤ (ij.2.val : ℝ) := by exact_mod_cast hstep
  have hd : 0 ≤ d := by dsimp [d]; linarith [le_max_right c 0]
  have hcd : c < d := by dsimp [d]; linarith [le_max_left c 0]
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hmul := mul_le_mul_of_nonneg_right hstep' hd
  linarith

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
variable {N : ℕ} {B : BlockShape N} {π : Blocks F B}
variable {σ τ : Equiv.Perm (Fin B.length)}

/-- The product's inversion chamber lies in both convergence chambers when lengths add,
using the permuted spectral parameter for the left operator. -/
theorem mem_inversionChambers_of_length_additive
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {s : Fin B.length → ℂ} {c : ℝ} (hs : s ∈ inversionChamber (τ * σ) c) :
    s ∈ inversionChamber σ c ∧ permutedParameter σ s ∈ inversionChamber τ c := by
  have hsplit := (permutationInversions_mul_of_length_additive τ σ hlen).1
  constructor
  · intro ij hij
    apply hs ij
    rw [hsplit]
    exact Finset.mem_union_left _ hij
  · intro ij hij
    apply hs (permutationOnPairs σ.symm ij)
    rw [hsplit]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩)

/-- For length-additive permutations, any three presentations of the unnormalized integrals
are regular and satisfy the composition identity on a common nonempty open chamber. -/
theorem unnormalized_comp_on_inversionChamber
    (μ : AdditiveHaarMeasure F)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hP : IsUnnormalizedPresentation μ σ π P)
    (hQ : IsUnnormalizedPresentation (B := permutedShape B σ) μ τ (permutedBlocks σ π) Q)
    (hR : IsUnnormalizedPresentation μ (τ * σ) π R) :
    ∃ c : ℝ, ∀ s ∈ inversionChamber (τ * σ) c,
      P.IsRegularAt s ∧ Q.IsRegularAt (permutedParameter σ s) ∧ R.IsRegularAt s ∧
      (Q.value (permutedParameter σ s)).1.comp (P.value s).1 = (R.value s).1 := by
  obtain ⟨cP, hP⟩ := hP
  obtain ⟨cQ, hQ⟩ := hQ
  obtain ⟨cR, hR⟩ := hR
  refine ⟨max cP (max cQ cR), fun s hs => ?_⟩
  obtain ⟨hsP, hsQ⟩ := mem_inversionChambers_of_length_additive hlen hs
  obtain ⟨hPs, hPi⟩ := hP s fun ij h => (le_max_left _ _).trans_lt (hsP ij h)
  obtain ⟨hQs, hQi⟩ := hQ (permutedParameter σ s) fun ij h =>
    ((le_max_left cQ cR).trans (le_max_right cP _)).trans_lt (hsQ ij h)
  obtain ⟨hRs, hRi⟩ := hR s fun ij h =>
    ((le_max_right cQ cR).trans (le_max_right cP _)).trans_lt (hs ij h)
  exact ⟨hPs, hQs, hRs, intertwiningIntegral_comp_of_length_additive μ π s hlen hPi hQi hRi⟩

omit [BorelSpace F] in
/-- The numerator of the normalizing factor is nonzero on an open dense set. -/
theorem normalizingNumerator_nonzero_open_dense
    (S : ParameterSystem F) {m : ℕ} (u : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) :
    IsOpen {s | normalizingNumerator S u ds s ≠ 0} ∧
      Dense {s | normalizingNumerator S u ds s ≠ 0} := by
  let f (ij : Fin m × Fin m) (s : Fin m → ℂ) :=
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (1 + s ij.1 - s ij.2)
  have hfactor (ij : Fin m × Fin m) (hij : ij ∈ permutationInversions m u) :
      IsOpen {s | f ij s ≠ 0} ∧ Dense {s | f ij s ≠ 0} := by
    let L := S.pairL (ds ij.1) ((ds ij.2).map S.dual)
    have hdiff : Differentiable ℂ (f ij) :=
      L.entire.comp
        (((differentiable_const (1 : ℂ)).add (differentiable_apply ij.1)).sub
          (differentiable_apply ij.2))
    have hne := ne_of_lt ((mem_permutationInversions_iff m u ij).mp hij).1
    obtain ⟨z, hz⟩ := L.nonzero
    let s (i : Fin m) : ℂ := if i = ij.1 then z - 1 else 0
    have hs : 1 + s ij.1 - s ij.2 = z := by
      simp [s, hne.symm]
    refine ⟨isOpen_ne.preimage hdiff.continuous,
      Langlands.Analysis.SeveralComplex.dense_ne_zero hdiff ?_⟩
    intro heq
    have hzero : f ij s = 0 := congrFun heq s
    exact hz (show L.denominator z = 0 by simpa only [f, hs] using hzero)
  have hprod (T : Finset (Fin m × Fin m)) (hT : T ⊆ permutationInversions m u) :
      IsOpen {s | (∏ ij ∈ T, f ij s) ≠ 0} ∧ Dense {s | (∏ ij ∈ T, f ij s) ≠ 0} := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert ij T hTij ih =>
      obtain ⟨ho, hd⟩ := hfactor ij (hT (Finset.mem_insert_self _ _))
      obtain ⟨ho', hd'⟩ := ih (fun ab hab => hT (Finset.mem_insert_of_mem hab))
      simp only [Finset.prod_insert hTij, mul_ne_zero_iff]
      exact ⟨ho.inter ho', hd.inter_of_isOpen_left hd' ho⟩
  exact hprod _ (Finset.Subset.refl _)

omit [MeasurableSpace F] [BorelSpace F] in
/-- At a regular parameter of the unnormalized presentation, its value replaces its
numerator and denominator in the normalization equality. -/
theorem smul_num_eq_smul_value
    {C : BlockShape N} {ρ : Blocks F C}
    {θ : (Fin B.length → ℂ) → Fin C.length → ℂ}
    (P U : MeromorphicFamily π ρ id θ) (s : Fin B.length → ℂ) {n d : ℂ}
    (hU : U.IsRegularAt s)
    (h : (n * U.den s) • P.num s = (P.den s * d) • U.num s) :
    n • (P.num s).1 = (P.den s * d) • (U.value s).1 := by
  have h' : (n * U.den s) • (P.num s).1 = (P.den s * d) • (U.num s).1 :=
    congrArg Subtype.val h
  calc
    _ = (U.den s)⁻¹ • ((n * U.den s) • (P.num s).1) := by
      rw [smul_smul, mul_left_comm, inv_mul_cancel₀ hU, mul_one]
    _ = _ := by
      rw [h', smul_comm]
      rfl

/-- Compatibility of the scalar factors gives the cleared normalized composition
on a nonempty open subset of the convergence chamber. -/
theorem normalized_comp_on_open_of_length_additive
    (S : ParameterSystem F) (a : Fˣ)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hP : IsNormalizedPresentation S a σ π P)
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π) Q)
    (hR : IsNormalizedPresentation S a (τ * σ) π R)
    (hscalar : ∀ {ds es fs}, IsBlockParameters S π ds →
      IsBlockParameters S (permutedBlocks σ π) es → IsBlockParameters S π fs →
      ∀ s,
        normalizingNumerator S (τ * σ) fs s =
          normalizingNumerator S σ ds s * normalizingNumerator S τ es (permutedParameter σ s) ∧
        normalizingDenominator S (τ * σ) fs a s =
          normalizingDenominator S σ ds a s *
            normalizingDenominator S τ es a (permutedParameter σ s)) :
    ∃ V : Set (Fin B.length → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ s ∈ V,
        R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
          (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1 := by
  obtain ⟨ds, P₀, hds, hP₀, hP⟩ := hP
  obtain ⟨es, Q₀, hes, hQ₀, hQ⟩ := hQ
  obtain ⟨fs, R₀, hfs, hR₀, hR⟩ := hR
  obtain ⟨c, hc⟩ := unnormalized_comp_on_inversionChamber _ hlen hP₀ hQ₀ hR₀
  obtain ⟨ho, hd⟩ := normalizingNumerator_nonzero_open_dense S (τ * σ) fs
  refine ⟨inversionChamber (τ * σ) c ∩ {s | normalizingNumerator S (τ * σ) fs s ≠ 0},
    (isOpen_inversionChamber _ _).inter ho,
    dense_iff_inter_open.mp hd _ (isOpen_inversionChamber _ _) (inversionChamber_nonempty _ _),
    fun s hs => ?_⟩
  obtain ⟨hPr, hQr, hRr, hcomp⟩ := hc s hs.1
  obtain ⟨hnum, hden⟩ := hscalar hds hes hfs s
  let t := permutedParameter σ s
  let n₁ := normalizingNumerator S σ ds s
  let n₂ := normalizingNumerator S τ es t
  let n₃ := normalizingNumerator S (τ * σ) fs s
  let d₁ := normalizingDenominator S σ ds a s
  let d₂ := normalizingDenominator S τ es a t
  let d₃ := normalizingDenominator S (τ * σ) fs a s
  have eqP : n₁ • (P.num s).1 = (P.den s * d₁) • (P₀.value s).1 :=
    smul_num_eq_smul_value P P₀ s hPr (hP s)
  have eqQ : n₂ • (Q.num t).1 = (Q.den t * d₂) • (Q₀.value t).1 :=
    smul_num_eq_smul_value Q Q₀ t hQr (hQ t)
  have eqR : n₃ • (R.num s).1 = (R.den s * d₃) • (R₀.value s).1 :=
    smul_num_eq_smul_value R R₀ s hRr (hR s)
  change n₃ = n₁ * n₂ at hnum
  change d₃ = d₁ * d₂ at hden
  have hcancel : n₃ ≠ 0 := hs.2
  apply (smul_right_injective _ hcancel)
  change n₃ • (R.den s • (Q.num t).1.comp (P.num s).1) =
    n₃ • ((P.den s * Q.den t) • (R.num s).1)
  have hscale : n₃ • (R.den s • (Q.num t).1.comp (P.num s).1) =
      R.den s • (n₂ • (Q.num t).1).comp (n₁ • (P.num s).1) := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp, hnum]
    simp only [smul_smul]
    congr 1
    ring
  rw [hscale, eqP, eqQ, smul_comm n₃ (P.den s * Q.den t), eqR, hden]
  apply LinearMap.ext
  intro f
  have hvalue : (Q₀.value t).1 ((P₀.value s).1 f) = (R₀.value s).1 f :=
    LinearMap.congr_fun hcomp f
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.map_smul, hvalue]
  change R.den s • (Q.den t * d₂) • (P.den s * d₁) • (R₀.value s).1 f =
    (P.den s * Q.den t) • (R.den s * (d₁ * d₂)) • (R₀.value s).1 f
  simp only [smul_smul]
  refine congrArg (fun c : ℂ => c • (R₀.value s).1 f) ?_
  ring

/-- Length-additive normalized composition over `ℂ` on a nonempty open set. -/
theorem complex_normalized_comp_on_open_of_length_additive
    {π : Blocks ℂ B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (a : ℂˣ)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hP : IsNormalizedPresentation complexParameterSystem a σ π P)
    (hQ : IsNormalizedPresentation complexParameterSystem a (B := permutedShape B σ) τ
      (permutedBlocks σ π) Q)
    (hR : IsNormalizedPresentation complexParameterSystem a (τ * σ) π R) :
    ∃ V : Set (Fin B.length → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ s ∈ V,
        R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
          (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1 := by
  apply normalized_comp_on_open_of_length_additive complexParameterSystem a hlen hP hQ hR
  intro ds es fs hds hes hfs s
  obtain ⟨hnum₃, hden₃⟩ :=
    complexNormalizingFactors_eq hπ hfs hds (τ * σ) a s
  have htransport : IsBlockParameters complexParameterSystem (permutedBlocks σ π)
      (ds ∘ σ.symm) := fun i => hds (σ.symm i)
  obtain ⟨hnum₂, hden₂⟩ := complexNormalizingFactors_eq (π := permutedBlocks σ π)
    (fun i => hπ (σ.symm i)) htransport hes τ a (permutedParameter σ s)
  exact ⟨(hnum₃.trans
    (normalizingNumerator_mul_of_length_additive complexParameterSystem τ σ hlen ds s)).trans
      (congrArg (normalizingNumerator complexParameterSystem σ ds s * ·) hnum₂),
    (hden₃.trans
    (normalizingDenominator_mul_of_length_additive complexParameterSystem τ σ hlen ds a s)).trans
      (congrArg (normalizingDenominator complexParameterSystem σ ds a s * ·) hden₂)⟩

end Langlands.NormalizedIntertwining.Archimedean
