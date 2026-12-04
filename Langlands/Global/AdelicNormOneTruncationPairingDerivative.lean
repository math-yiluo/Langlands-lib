import Langlands.Global.AdelicRelativeTruncationParameterDerivative
import Langlands.Global.ArthurTruncationWeightedPairingBound
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Differentiation of a single-truncation pairing on the norm-one quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped CategoryTheory.MonObj Classical ContDiff

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Automorphic.GroupSchemeFunctions RepresentationGrowth AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "H" => adelicSourceNorm F G rho
local notation "Λ" => truncation hG hi D hK hρ

/-- The kernel with truncation in its first input on the norm-one rational quotient. -/
def normOneSingleTruncationKernel (Tp : V T) (φ ψ : A → ℂ) (q : Q) : ℂ :=
  Λ Tp φ q.out.val * starRingEnd ℂ (ψ q.out.val)

local notation "kernel" => normOneSingleTruncationKernel hG hi D hK hρ

set_option maxHeartbeats 4400000 in
include hν in
/-- The derivative of the integral is the sum with the derivative on each
factor. Local uniform bounds for the same finite-level differential operators
and polynomial growth supply absolute integrability of both derivative terms. -/
theorem exists_hasDerivAt_normOneSingleTruncationPairing
    (hN : 0 < N) (hClosed : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
      ∀ (L : Subgroup (FiniteAdelicGroupPoints F G))
        (hLc : IsCompact (L : Set (FiniteAdelicGroupPoints F G))),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) →
      ∀ (p : ℝ) (n : ℕ), 0 < n →
      ∀ (f df g dg : ℝ → A → ℂ) (t₀ r : ℝ), 0 < r →
      let S := Metric.ball t₀ r
      (∀ t ∈ S, Continuous (f t) ∧ Continuous (g t) ∧ Continuous (dg t)) →
      ContinuousOn (fun z : ℝ × A => df z.1 z.2) (Metric.closedBall t₀ r ×ˢ Set.univ) →
      (∀ t ∈ S,
        IsLeftInvariantUnder F G Γ (f t) ∧ IsLeftInvariantUnder F G Γ (df t) ∧
        IsLeftInvariantUnder F G Γ (g t) ∧ IsLeftInvariantUnder F G Γ (dg t)) →
      (∀ t ∈ S, IsNormOneCr atlas ∞ L hLc (fun x => f t x) ∧
        IsNormOneCr atlas ∞ L hLc (fun x => df t x)) →
      (∀ X : NormOneDifferentialWord e, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ S, ∀ x : A₁,
        ‖normOneDifferential atlas X (fun y => f t y) x‖ ≤ B * H x ^ p ∧
        ‖normOneDifferential atlas X (fun y => df t y) x‖ ≤ B * H x ^ p) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ x : A₁,
        ‖g t x‖ ≤ C * H x ^ (n : ℝ) ∧ ‖dg t x‖ ≤ C * H x ^ (n : ℝ)) →
      (∀ t ∈ S, ∀ x : A, HasDerivAt (fun s => f s x) (df t x) t ∧
        HasDerivAt (fun s => g s x) (dg t x) t) →
      Integrable (kernel Tp (f t₀) (g t₀)) μ ∧
      Integrable (kernel Tp (df t₀) (g t₀)) μ ∧ Integrable (kernel Tp (f t₀) (dg t₀)) μ ∧
      HasDerivAt (fun t => ∫ q, kernel Tp (f t) (g t) q ∂μ)
        ((∫ q, kernel Tp (df t₀) (g t₀) q ∂μ) + (∫ q, kernel Tp (f t₀) (dg t₀) q ∂μ)) t₀ := by
  obtain ⟨cB, hB⟩ := exists_normOneTruncation_weightedPairing_le atlas hG hi D hK hρ rho hν hN hClosed
  obtain ⟨cM, hM⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cB cM, ?_⟩
  intro Tp hTp L hLc hLo p n hn f df g dg t₀ r hr S hc hdc hi' hs hb hg hd
  have hTpB (α : characterLattice T) (ha : α ∈ simpleRelativeRoots i ν) :
      cB < eval T α Tp := (le_max_left _ _).trans_lt (hTp α ha)
  obtain ⟨ops, B, _, hEst⟩ := hB {Tp}
    (fun α _ => by rw [Set.image_singleton]; exact bddAbove_singleton)
    (fun X hX => (Set.mem_singleton_iff.mp hX).symm ▸ hTpB) L hLc hLo p n hn
  choose b hb₀ hcoeff using hb
  obtain ⟨C, hC, hCg⟩ := hg
  let M := C * (B * ∑ X ∈ ops, b X)
  let : IsFiniteMeasure μ := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  have ht₀ : t₀ ∈ S := Metric.mem_ball_self hr
  have hS : ∀ᶠ t in 𝓝 t₀, t ∈ S := Metric.ball_mem_nhds _ hr
  have hdfc (t : ℝ) (ht : t ∈ S) : Continuous (df t) :=
    hdc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨Metric.ball_subset_closedBall ht, Set.mem_univ _⟩)
  have hmeas (a b : A → ℂ) (ha : Continuous a) (hb : Continuous b)
      (hai : IsLeftInvariantUnder F G Γ a) (hbi : IsLeftInvariantUnder F G Γ b) :
      Measurable (kernel Tp a b) := by
    have hloc : IsLocallyBoundedInvariant Γ a :=
      ⟨ha.measurable, fun C hC => hC.exists_bound_of_continuousOn ha.continuousOn, hai⟩
    have hl := ((hM Tp (fun α hα => (le_max_right _ _).trans_lt (hTp α hα))).1 a hloc).1
    exact LeftCosetSpace.measurable_out_of_invariant_complex Γ₁
      ((hl.1.comp measurable_subtype_coe).mul
        (Complex.continuous_conj.measurable.comp (hb.measurable.comp measurable_subtype_coe)))
      (fun rQ hγ x => by
        have hγ' := mem_rationalSubgroup_of_mem_rationalNormOne hγ
        change Λ Tp a (rQ.val * x.val) * starRingEnd ℂ (b (rQ.val * x.val)) = _
        rw [hl.2.2 _ hγ', hbi _ hγ']
        rfl)
  have hboundKernel (a b' : A → ℂ) (ha : IsNormOneCr atlas ∞ L hLc (fun x => a x))
      (hDa : ∀ X ∈ ops, ∀ x : A₁, ‖normOneDifferential atlas X (fun y => a y) x‖ ≤ b X * H x ^ p)
      (hbi : IsLeftInvariantUnder F G Γ b')
      (hDb : ∀ x : A₁, ‖b' x‖ ≤ C * H x ^ (n : ℝ)) (q : Q) :
      ‖kernel Tp a b' q‖ ≤ M := by
    have h := hEst (fun x => a x) ha b (fun X _ => hb₀ X) hDa (fun x => b' x) C hC
      (fun rQ hγ x => hbi _ (mem_rationalSubgroup_of_mem_rationalNormOne hγ) _) hDb
      Tp (Set.mem_singleton Tp) q.out
    rwa [normOneTruncation_restrict hG hi D hK hρ hν] at h
  have hleft (t : ℝ) (ht : t ∈ S) (q : Q) : ‖kernel Tp (df t) (g t) q‖ ≤ M :=
    hboundKernel _ _ (hs t ht).2 (fun X _ x => (hcoeff X t ht x).2) (hi' t ht).2.2.1
      (fun x => (hCg t ht x).1) q
  have hright (t : ℝ) (ht : t ∈ S) (q : Q) : ‖kernel Tp (f t) (dg t) q‖ ≤ M :=
    hboundKernel _ _ (hs t ht).1 (fun X _ x => (hcoeff X t ht x).1) (hi' t ht).2.2.2
      (fun x => (hCg t ht x).2) q
  have h₀ : Integrable (kernel Tp (f t₀) (g t₀)) μ :=
    Integrable.of_bound (hmeas _ _ (hc t₀ ht₀).1 (hc t₀ ht₀).2.1
      (hi' t₀ ht₀).1 (hi' t₀ ht₀).2.2.1).aestronglyMeasurable M
      (ae_of_all _ (hboundKernel _ _ (hs t₀ ht₀).1 (fun X _ x => (hcoeff X t₀ ht₀ x).1)
        (hi' t₀ ht₀).2.2.1 (fun x => (hCg t₀ ht₀ x).1)))
  have hL : Integrable (kernel Tp (df t₀) (g t₀)) μ :=
    Integrable.of_bound (hmeas _ _ (hdfc t₀ ht₀) (hc t₀ ht₀).2.1
      (hi' t₀ ht₀).2.1 (hi' t₀ ht₀).2.2.1).aestronglyMeasurable M (ae_of_all _ (hleft t₀ ht₀))
  have hR : Integrable (kernel Tp (f t₀) (dg t₀)) μ :=
    Integrable.of_bound (hmeas _ _ (hc t₀ ht₀).1 (hc t₀ ht₀).2.2
      (hi' t₀ ht₀).1 (hi' t₀ ht₀).2.2.2).aestronglyMeasurable M (ae_of_all _ (hright t₀ ht₀))
  let derivKernel (t : ℝ) (q : Q) := kernel Tp (df t) (g t) q + kernel Tp (f t) (dg t) q
  have hpoint (q : Q) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun s => kernel Tp (f s) (g s) q) (derivKernel t q) t := by
    let r' := r - dist t t₀
    have hr' : 0 < r' := sub_pos.mpr (Metric.mem_ball.mp ht)
    have hball : Metric.ball t r' ⊆ S := by
      intro s hs
      have h := Metric.mem_ball.mp hs
      change dist s t < r - dist t t₀ at h
      exact Metric.mem_ball.mpr ((dist_triangle s t t₀).trans_lt (by linarith))
    have hcl : Metric.closedBall t r' ⊆ Metric.closedBall t₀ r := by
      intro s hs
      have h := Metric.mem_closedBall.mp hs
      change dist s t ≤ r - dist t t₀ at h
      exact Metric.mem_closedBall.mpr ((dist_triangle s t t₀).trans (by linarith))
    have hdT := hasDerivAt_truncation_of_continuousOn hG hi hν D hK hρ Tp q.out.val hr'
      (fun s hs => (hc s (hball hs)).1) (hdfc t ht)
      (hdc.mono fun z hz => ⟨hcl hz.1, hz.2⟩)
      (fun s hs => (hi' s (hball hs)).1) (hi' t ht).2.1 (fun s hs x => (hd s (hball hs) x).1)
    have hconj : HasDerivAt (fun s => starRingEnd ℂ (g s q.out.val)) (starRingEnd ℂ (dg t q.out.val)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd t ht q.out.val).2
    simpa only [normOneSingleTruncationKernel, derivKernel, Pi.mul_def, add_comm] using hdT.mul hconj
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => kernel Tp (f t) (g t)) (F' := derivKernel) (bound := fun _ => M + M) hS
    (hS.mono fun t ht => (hmeas _ _ (hc t ht).1 (hc t ht).2.1
      (hi' t ht).1 (hi' t ht).2.2.1).aestronglyMeasurable) h₀
    (hL.aestronglyMeasurable.add hR.aestronglyMeasurable)
    (ae_of_all _ fun q t ht => (norm_add_le _ _).trans (add_le_add (hleft t ht q) (hright t ht q)))
    (integrable_const _) (ae_of_all _ hpoint)).2
  exact ⟨h₀, hL, hR, by simpa only [derivKernel, integral_add hL hR] using hdiff⟩

end Langlands.Global.ArthurTruncation
