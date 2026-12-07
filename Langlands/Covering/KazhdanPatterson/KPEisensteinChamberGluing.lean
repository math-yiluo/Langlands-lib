import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction

/-!
# Continuations of the Kazhdan–Patterson Eisenstein series agree with the series on the chamber

Let `E'` be a continuation of the Eisenstein series `ν ↦ E(g, F ν)` of a flat family `F` through a
section `f ∈ 𝓕₀(ω)` with real exponent `λ`: `E' ν = E(·, F ν)` for `Re ν` sufficiently regular, and
`ν ↦ E' ν g` is meromorphic with domain of holomorphy `U` for every `g`. The series is holomorphic
on the convex open set `kpEisensteinConvergenceSet λ` of parameters `ν` with `λ + Re ν` dominant,
so `E' ν = E(·, F ν)` for every `ν` in this set and in `U`, and the series glues with `E'` to a
meromorphic function with domain `U ∪ kpEisensteinConvergenceSet λ`. The same holds for the
normalized intertwining integrals `M(w, ν) f`.

The identity theorem used is a local form of `IsMeromorphicOn.eq_of_eqOn_isOpen`: a function
holomorphic on a connected open set `C` and a meromorphic function that agree on a nonempty open
subset of `C` agree on `C` wherever the meromorphic function is holomorphic.
-/
noncomputable section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped Manifold

universe u v w

namespace Langlands.Analysis.Meromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Identity theorem for a holomorphic and a meromorphic function.** Let `S` be complex
differentiable on a preconnected open set `C` and `f` meromorphic with domain of holomorphy `U`.
If `S = f` on `V ∩ U` for a nonempty open `V ⊆ C`, then `S = f` on `C ∩ U`. -/
theorem eqOn_of_differentiableOn_of_isMeromorphicOn {S f : E → ℂ} {C U V : Set E}
    (hS : DifferentiableOn ℂ S C) (hCo : IsOpen C) (hCc : IsPreconnected C)
    (hf : IsMeromorphicOn 𝓘(ℂ, E) f U) (hVo : IsOpen V) (hVne : V.Nonempty) (hVC : V ⊆ C)
    (heq : ∀ s ∈ V, s ∈ U → S s = f s) :
    ∀ s ∈ C, s ∈ U → S s = f s := by
  obtain ⟨hUo, hUd, hfd, hloc⟩ := isMeromorphicOn_iff.1 hf
  obtain ⟨v, hv⟩ := hVne
  have hlocS : HasLocalDenominators S C C := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hCo t ht
    exact ⟨ball t ε, isOpen_ball, (convex_ball t ε).isPreconnected, mem_ball_self hε,
      fun _ => 1, S, differentiableOn_const 1, ⟨t, mem_ball_self hε, one_ne_zero⟩, hS.mono hball,
      fun s _ => one_mul (S s)⟩
  have hlocf : HasLocalDenominators f U C := by
    intro t _
    obtain ⟨W, hWo, hWc, htW, g, h, hg, hne, hh, he⟩ := hloc t
    exact ⟨W, hWo, hWc.isPreconnected, htW, g, h, hg, hne, hh, he⟩
  have h := eq_of_hasLocalDenominators hCo hCc hCo hUo subset_closure
    (fun s _ => hUd.closure_eq ▸ mem_univ s) hS.continuousOn hfd.continuousOn hlocS hlocf
    (hVC hv) (Filter.mem_of_superset (hVo.mem_nhds hv) fun s hs _ hsU => heq s hs hsU)
  intro s hsC hsU
  exact h s hsC hsC hsU

end Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-! ### The chamber of convergence -/

section Chamber

variable {r : ℕ}

/-- The set of parameters `ν` with `λ + Re ν` dominant is convex. -/
theorem convex_kpEisensteinConvergenceSet (l : Fin r → ℝ) :
    Convex ℝ (kpEisensteinConvergenceSet l) := by
  intro x hx y hy a b ha hb hab i j hij
  have h1 := hx i j hij
  have h2 := hy i j hij
  obtain rfl : b = 1 - a := by linarith
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | rfl
  · nlinarith [mul_pos ha' (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h2).le]
  · linarith

/-- The set of `R₀`-regular parameters is open. -/
theorem isOpen_setOf_isKPRegularParameter (R₀ : ℝ) :
    IsOpen {ν : Fin r → ℂ | IsKPRegularParameter R₀ ν} := by
  have h : {ν : Fin r → ℂ | IsKPRegularParameter R₀ ν} = ⋂ i : Fin r, ⋂ j : Fin r,
      {ν : Fin r → ℂ | j.val = i.val + 1 → R₀ < (ν i).re - (ν j).re} := by
    ext ν
    simp only [IsKPRegularParameter, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : j.val = i.val + 1
  · simp only [hij, forall_const]
    exact isOpen_lt continuous_const (by fun_prop)
  · simp only [hij, false_implies, Set.ofPred_true, isOpen_univ]

/-- For every `R₀`, some `R₀`-regular parameter lies in `kpEisensteinConvergenceSet λ`: take
`νᵢ = -M i` for `M` large. -/
theorem exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter (l : Fin r → ℝ) (R₀ : ℝ) :
    ∃ ν, ν ∈ kpEisensteinConvergenceSet l ∧ IsKPRegularParameter R₀ ν := by
  set M : ℝ := |R₀| + 2 + 2 * ∑ k, |l k| with hM
  have hl (k : Fin r) : |l k| ≤ ∑ k, |l k| :=
    Finset.single_le_sum (f := fun k => |l k|) (fun k _ => abs_nonneg (l k)) (Finset.mem_univ k)
  have hdiff (i j : Fin r) (hij : j.val = i.val + 1) :
      (((-(M * (i.val : ℝ)) : ℝ) : ℂ)).re - (((-(M * (j.val : ℝ)) : ℝ) : ℂ)).re = M := by
    have hij' : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
    simp only [Complex.ofReal_re, hij']
    ring
  refine ⟨fun i => ((-(M * (i.val : ℝ)) : ℝ) : ℂ), fun i j hij => ?_, fun i j hij => ?_⟩
  · have h := hdiff i j hij
    have hi := hl i
    have hj := hl j
    have hli := neg_abs_le (l i)
    have hlj := le_abs_self (l j)
    have hR := abs_nonneg R₀
    show 1 < l i + _ - (l j + _)
    linarith
  · rw [hdiff i j hij]
    have := le_abs_self R₀
    have : 0 ≤ ∑ k, |l k| := Finset.sum_nonneg fun k _ => abs_nonneg (l k)
    linarith

/-- The `R₀`-regular parameters in `kpEisensteinConvergenceSet λ` form a nonempty open set. -/
theorem isOpen_kpEisensteinConvergenceSet_inter_regular (l : Fin r → ℝ) (R₀ : ℝ) :
    IsOpen (kpEisensteinConvergenceSet l ∩ {ν | IsKPRegularParameter R₀ ν}) ∧
      (kpEisensteinConvergenceSet l ∩ {ν | IsKPRegularParameter R₀ ν}).Nonempty :=
  ⟨(isOpen_kpEisensteinConvergenceSet l).inter (isOpen_setOf_isKPRegularParameter R₀),
    exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l R₀⟩

open Classical in
/-- The family equal to `S ν` for `ν ∈ kpEisensteinConvergenceSet λ` (where `λ + Re ν` is
dominant) and to `T ν` elsewhere. With `S` the Eisenstein series (or intertwining integral) of a
flat family and `T` a continuation, this is the continuation that equals the convergent series on
the whole chamber. -/
def kpChamberGlue (l : Fin r → ℝ) {X : Type*} (S T : (Fin r → ℂ) → X → ℂ) (ν : Fin r → ℂ) :
    X → ℂ :=
  if ν ∈ kpEisensteinConvergenceSet l then S ν else T ν

theorem kpChamberGlue_of_mem (l : Fin r → ℝ) {X : Type*} (S T : (Fin r → ℂ) → X → ℂ)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l) : kpChamberGlue l S T ν = S ν :=
  ite_eq_left hν

theorem kpChamberGlue_of_notMem (l : Fin r → ℝ) {X : Type*} (S T : (Fin r → ℂ) → X → ℂ)
    {ν : Fin r → ℂ} (hν : ν ∉ kpEisensteinConvergenceSet l) : kpChamberGlue l S T ν = T ν :=
  ite_eq_right hν

/-- If `S = T` at the points of `kpEisensteinConvergenceSet λ` in `U`, then the glued family is `T`
on `U`. -/
theorem kpChamberGlue_of_mem_of_eq (l : Fin r → ℝ) {X : Type*} {S T : (Fin r → ℂ) → X → ℂ}
    {U : Set (Fin r → ℂ)} (hST : ∀ ν ∈ kpEisensteinConvergenceSet l, ν ∈ U → S ν = T ν)
    {ν : Fin r → ℂ} (hν : ν ∈ U) : kpChamberGlue l S T ν = T ν := by
  by_cases hνC : ν ∈ kpEisensteinConvergenceSet l
  · rw [kpChamberGlue_of_mem l S T hνC, hST ν hνC hν]
  · exact kpChamberGlue_of_notMem l S T hνC

/-- **Gluing.** If `T` is meromorphic with domain `U` at every `g`, `S` is holomorphic on
`kpEisensteinConvergenceSet λ` at every `g`, and `S = T` at the points of
`kpEisensteinConvergenceSet λ` in `U`, then the glued family is meromorphic with domain
`U ∪ kpEisensteinConvergenceSet λ` at every `g`. -/
theorem isMeromorphicOn_kpChamberGlue (l : Fin r → ℝ) {X : Type*} {S T : (Fin r → ℂ) → X → ℂ}
    {U : Set (Fin r → ℂ)} (hT : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => T ν g) U)
    (hS : ∀ g, DifferentiableOn ℂ (fun ν => S ν g) (kpEisensteinConvergenceSet l))
    (hST : ∀ ν ∈ kpEisensteinConvergenceSet l, ν ∈ U → S ν = T ν) (g : X) :
    IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => kpChamberGlue l S T ν g)
      (U ∪ kpEisensteinConvergenceSet l) := by
  classical
  have h := isMeromorphicOn_piecewise_of_eqOn (hT g) (isOpen_kpEisensteinConvergenceSet l) (hS g)
    fun ν hν => congrFun (hST ν hν.1 hν.2) g
  convert h using 1
  funext ν
  by_cases hν : ν ∈ kpEisensteinConvergenceSet l
  · rw [kpChamberGlue_of_mem l S T hν, Set.piecewise_eq_of_mem _ _ _ hν]
  · rw [kpChamberGlue_of_notMem l S T hν, Set.piecewise_eq_of_notMem _ _ _ hν]

end Chamber

/-! ### Gluing on the Kazhdan–Patterson cover -/

section Gluing

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- **A continuation of the Eisenstein series agrees with the series on the chamber.** Let
`f ∈ 𝓕₀(ω)` have real exponent `λ`, `F` be the flat family through `f`, and `E'` be a
continuation of `E(·, F ν)` (equal to it for `Re ν` sufficiently regular) with `ν ↦ E' ν g`
meromorphic with domain `U` for every `g`. Then `E(·, F ν) = E' ν` for every `ν` with `λ + Re ν`
dominant and `ν ∈ U`. -/
theorem kpEisensteinSeries_eq_of_isKPEisensteinContinuation {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    {E' : (Fin r → ℂ) → D.cocycle.Extension → ℂ} {U : Set (Fin r → ℂ)}
    (hE' : IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D) (kpEisensteinSeries D σ)
      f E')
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E' ν g) U)
    {ν : Fin r → ℂ} (hνC : ν ∈ kpEisensteinConvergenceSet l) (hνU : ν ∈ U) :
    kpEisensteinSeries D σ (F ν) = E' ν := by
  obtain ⟨R₀, hR₀⟩ := hE'
  obtain ⟨hVo, hVne⟩ := isOpen_kpEisensteinConvergenceSet_inter_regular l R₀
  funext g
  exact eqOn_of_differentiableOn_of_isMeromorphicOn
    (differentiableOn_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf hF g)
    (isOpen_kpEisensteinConvergenceSet l) (convex_kpEisensteinConvergenceSet l).isPreconnected
    (hmer g) hVo hVne inter_subset_left
    (fun s hs _ => (congrFun (hR₀ s hs.2 F hF) g).symm) ν hνC hνU

/-- **Gluing the Eisenstein series with a continuation.** Under the hypotheses of
`kpEisensteinSeries_eq_of_isKPEisensteinContinuation`, the family equal to `E(·, F ν)` for
`λ + Re ν` dominant and to `E' ν` otherwise equals `E' ν` for `ν ∈ U` and is meromorphic with
domain `U ∪ kpEisensteinConvergenceSet λ` at every `g`. -/
theorem isMeromorphicOn_kpChamberGlue_kpEisensteinSeries {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    {E' : (Fin r → ℂ) → D.cocycle.Extension → ℂ} {U : Set (Fin r → ℂ)}
    (hE' : IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D) (kpEisensteinSeries D σ)
      f E')
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E' ν g) U)
    :
    (∀ ν ∈ U, kpChamberGlue l (fun ν => kpEisensteinSeries D σ (F ν)) E' ν = E' ν) ∧
      ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
        (fun ν => kpChamberGlue l (fun ν => kpEisensteinSeries D σ (F ν)) E' ν g)
        (U ∪ kpEisensteinConvergenceSet l) := by
  have hST : ∀ ν ∈ kpEisensteinConvergenceSet l, ν ∈ U → kpEisensteinSeries D σ (F ν) = E' ν :=
    fun ν hνC hνU => kpEisensteinSeries_eq_of_isKPEisensteinContinuation D c hOpen hπ hA σ hσ hω
      hl hf hF hE' hmer hνC hνU
  exact ⟨fun ν hν => kpChamberGlue_of_mem_of_eq l hST hν, isMeromorphicOn_kpChamberGlue l hmer
    (differentiableOn_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf hF) hST⟩

/-- **Holomorphy of the normalized intertwining integrals in the range of convergence.** For a
finite coefficient group, a Haar measure `μ` on `𝔸_K` of covolume one, a section `f ∈ 𝓕₀(ω)` with
real exponent `λ`, a flat family `F` through `f`, every permutation `w` and every `g`, the function
`ν ↦ M(w, ν) f (g) = I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}` is complex differentiable on
`kpEisensteinConvergenceSet λ`. -/
theorem differentiableOn_kpNormalizedIntertwining_flatBorelFamily [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ) {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) :
    DifferentiableOn ℂ (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν g)
      (kpEisensteinConvergenceSet l) := by
  let := D.adelicTopology
  have h1 := differentiableOn_borelIntertwiningIntegral_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ
    hω hl hf hF w g
  have h2 : Differentiable ℂ (fun ν : Fin r → ℂ => borelHeightCharacter (-fun i => ν (w⁻¹ i))
      (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)).choose) :=
    (differentiable_borelHeightCharacter _).comp
      (differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i)).neg
  exact h2.differentiableOn.mul h1

/-- On every `R₀`-regular parameter, a continuation `M'` of the intertwining integral equals the
normalized intertwining integral `kpNormalizedIntertwining`. -/
theorem kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation
    {f : D.cocycle.Extension → ℂ} {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (w : Equiv.Perm (Fin r))
    {M' : (Fin r → ℂ) → D.cocycle.Extension → ℂ} {R₀ : ℝ}
    (hR₀ : letI := D.adelicTopology
      ∀ ν : Fin r → ℂ, IsKPRegularParameter R₀ ν →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w
                (F ν) g =
              borelHeightCharacter (kpWeylParameter w ν) t * M' ν g)
    {ν : Fin r → ℂ} (hν : IsKPRegularParameter R₀ ν) :
    kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν = M' ν := by
  let := D.adelicTopology
  funext g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)
  have h1 := hR₀ ν hν F hF g t ht
  rw [borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht]
    at h1
  exact mul_left_cancel₀ (borelHeightCharacter_ne_zero _ t) h1

/-- **A continuation of the intertwining integral agrees with it on the chamber.** Let `f ∈ 𝓕₀(ω)`
have real exponent `λ`, `F` be the flat family through `f`, and `M'` be a continuation of
`M(w, ν) f` (`I_w (F ν) g = ∏ᵢ ‖tᵢ‖^{(wν)ᵢ} M' ν g` for `Re ν` sufficiently regular) with
`ν ↦ M' ν g` meromorphic with domain `U` for every `g`. Then `M(w, ν) f = M' ν`, that is
`kpNormalizedIntertwining w (F ν) ν = M' ν`, for every `ν` with `λ + Re ν` dominant and
`ν ∈ U`. -/
theorem kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation_of_mem [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ) {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (w : Equiv.Perm (Fin r))
    {M' : (Fin r → ℂ) → D.cocycle.Extension → ℂ} {U : Set (Fin r → ℂ)}
    (hM' : letI := D.adelicTopology
      IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w) w f
        M')
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) U)
    {ν : Fin r → ℂ} (hνC : ν ∈ kpEisensteinConvergenceSet l) (hνU : ν ∈ U) :
    kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν = M' ν := by
  obtain ⟨R₀, hR₀⟩ := hM'
  obtain ⟨hVo, hVne⟩ := isOpen_kpEisensteinConvergenceSet_inter_regular l R₀
  funext g
  exact eqOn_of_differentiableOn_of_isMeromorphicOn
    (differentiableOn_kpNormalizedIntertwining_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hf
      hF w g)
    (isOpen_kpEisensteinConvergenceSet l) (convex_kpEisensteinConvergenceSet l).isPreconnected
    (hmer g) hVo hVne inter_subset_left
    (fun s hs _ => congrFun (kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation D hOpen hπ
      hA σ hσ μ hF w hR₀ hs.2) g) ν hνC hνU

/-- **Gluing the normalized intertwining integral with a continuation.** Under the hypotheses of
`kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation_of_mem`, the family equal to
`M(w, ν) f` for `λ + Re ν` dominant and to `M' ν` otherwise equals `M' ν` for `ν ∈ U` and is
meromorphic with domain `U ∪ kpEisensteinConvergenceSet λ` at every `g`. -/
theorem isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ) {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (w : Equiv.Perm (Fin r))
    {M' : (Fin r → ℂ) → D.cocycle.Extension → ℂ} {U : Set (Fin r → ℂ)}
    (hM' : letI := D.adelicTopology
      IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w) w f
        M')
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) U) :
    (∀ ν ∈ U, kpChamberGlue l (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν)
        M' ν = M' ν) ∧
      ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
        (fun ν => kpChamberGlue l
          (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν) M' ν g)
        (U ∪ kpEisensteinConvergenceSet l) := by
  have hST : ∀ ν ∈ kpEisensteinConvergenceSet l, ν ∈ U →
      kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν = M' ν :=
    fun ν hνC hνU => kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation_of_mem D c hOpen
      hπ hA σ hσ μ hμ hω hl hf hF w hM' hmer hνC hνU
  exact ⟨fun ν hν => kpChamberGlue_of_mem_of_eq l hST hν, isMeromorphicOn_kpChamberGlue l hmer
    (differentiableOn_kpNormalizedIntertwining_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hf
      hF w) hST⟩

end Gluing

end Langlands.KazhdanPatterson
