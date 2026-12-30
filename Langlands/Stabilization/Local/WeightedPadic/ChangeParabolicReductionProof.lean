import Langlands.Stabilization.Local.WeightedPadic.ParabolicTransport
import Langlands.Stabilization.Local.WeightedPadic.CofinalWeightedCharacterProof
import Langlands.LinearAlgebra.GMFamilyInducedValues

/-! # Changing the base by successive wall crossings -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal BanachWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r w w'

namespace WeightBlock

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {V' : Type w'} [AddCommGroup V'] [Module ℂ V']
  {D : WeightBlock.{v,w,r,0} Λ V a} {D' : WeightBlock.{v,w',r,0} Λ V' a}
  {s : RealTorus Λ} {α : B} {v : a} {A : StrongDual ℝ a → D.H →L[ℂ] D'.H}
  {U : ℝ → D.H →L[ℂ] D.H}

private theorem half_error {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U : ℝ → H →L[ℂ] H} (h0 : U 0 = 1) (hU : DifferentiableAt ℝ U 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (U t - U (2⁻¹ * t) * U (2⁻¹ * t))) (𝓝 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun t => 2⁻¹ * t
  have hg : HasDerivAt g (2⁻¹) 0 := by
    simpa [g] using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)⁻¹
  have hd : HasDerivAt U (deriv U 0) (g 0) := by simpa [g] using hU.hasDerivAt
  have hh := hd.scomp 0 hg
  have he := hU.hasDerivAt.sub (hh.mul hh)
  have hsum (x : H →L[ℂ] H) : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x = x := by
    rw [← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have hz : HasDerivAt (fun t : ℝ => U t - U (2⁻¹ * t) * U (2⁻¹ * t)) 0 0 := by
    simpa only [Function.comp_apply, g, mul_zero, h0, one_mul, mul_one, hsum, sub_self] using! he
  let e := fun t : ℝ => t⁻¹ • (U t - U (2⁻¹ * t) * U (2⁻¹ * t))
  have hc : ContinuousAt e 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [e, h0] using hz.tendsto_slope_zero
  simpa [e] using hc.tendsto

private def positivePart {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (α : B) (v : a) (c : Finset B → StrongDual ℝ a → H) (Q : Finset B) (ℓ : StrongDual ℝ a) : H :=
  if α ∈ Q then ℓ v • c Q ℓ else 0

private theorem positive_germ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c : Finset B → StrongDual ℝ a → H} (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (hc : SmoothGerm R a c) : SmoothGerm R a (positivePart α v c) := by
  filter_upwards [hc] with ℓ hℓ
  constructor
  · intro Q hQ
    change ContDiffAt ℝ ∞ (fun l => positivePart α v c Q l) ℓ
    by_cases hp : α ∈ Q
    · have he : ContDiffAt ℝ ∞ (fun u : StrongDual ℝ a => u v) ℓ :=
        by fun_prop
      simpa only [positivePart, hp, ↓reduceIte] using! he.smul (hℓ.1 Q hQ)
    · simp only [positivePart, hp, ↓reduceIte]
      exact contDiffAt_const
  · intro Q hQ T hT w hqt hw
    unfold positivePart
    rw [hℓ.2 Q hQ T hT w hqt hw]
    by_cases he : ∀ t : ℝ, restrictedRoot a α ≠ t • w
    · simp only [hqt.2.2 α hα he]
    push Not at he
    obtain ⟨t, ht⟩ := he
    simp [← hv, ht, hw]

omit [FiniteDimensional ℝ B] in
private theorem half_tendsto (a : Submodule ℝ B) :
    Tendsto (fun ℓ : StrongDual ℝ a => (2 : ℝ)⁻¹ • ℓ) (𝓝 0) (𝓝 0) := by
  simpa only [smul_zero, id_eq] using
    (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹

private theorem transport_term (h : D.WallTransport D' s R α v A U) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a, ∀ x : D.H,
      let t := ℓ v
      let k := U (2⁻¹ * t)
      RegularWeight.chamber a (D'.J s) (D'.opp s) Q ℓ (A ℓ (k x)) =
        A 0 (RegularWeight.chamber a (D.J s) (D.opp s) Q ℓ
          (if α ∈ Q then U t x else k (k x))) := by
  have hcomp := h.2.2.2.2
  filter_upwards [hcomp, (half_tendsto a).eventually hcomp] with ℓ hl hh
  intro Q hQ x
  let m := (2 : ℝ)⁻¹ • ℓ
  let k := U ((2 : ℝ)⁻¹ * ℓ v)
  obtain ⟨hc, hc', hp, hn⟩ := hl Q hQ
  obtain ⟨-, -, hp', hn'⟩ := hh Q hQ
  change D'.muRatio s Q m (D'.forwardRatio s Q ℓ (A ℓ (k x))) =
    A 0 (D.muRatio s Q m (D.forwardRatio s Q ℓ (if α ∈ Q then U (ℓ v) x else k (k x))))
  have hk (z) : D.forwardRatio s Q ℓ (k z) = k (D.forwardRatio s Q ℓ z) :=
    DFunLike.congr_fun hc.eq z
  by_cases hQα : α ∈ Q
  · have hf (z) : D'.forwardRatio s Q ℓ (A ℓ z) = A 0 (D.forwardRatio s Q ℓ (U (ℓ v) z)) :=
      DFunLike.congr_fun (hp hQα).1 z
    have hk' : U (ℓ v) (k x) = k (U (ℓ v) x) := DFunLike.congr_fun hc'.eq x
    rw [ite_eq_left hQα, hf, hk', hk]
    exact DFunLike.congr_fun (hp' hQα).2 _
  · have hf (z) : D'.forwardRatio s Q ℓ (A ℓ z) = A 0 (D.forwardRatio s Q ℓ z) :=
      DFunLike.congr_fun (hn hQα).1 z
    rw [ite_eq_right hQα, hf, hk (k x)]
    exact DFunLike.congr_fun (hn' hQα).2 _

private theorem eval_limit {H H' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] {I : Type*} {l : Filter I}
    {f : I → H →L[ℂ] H'} {g : I → H} {F : H →L[ℂ] H'} {x : H}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (F x)) := by
  have hc : Continuous (fun z : (H →L[ℂ] H') × H => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (F, x)).comp (hf.prodMk_nhds hg)

private theorem split_error {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (h0 : U 0 = 1) (x : H) (t : ℝ) :
    f (U t x) = f (U (2⁻¹ * t) (U (2⁻¹ * t) x)) +
      (t • f) ((t⁻¹ • (U t - U (2⁻¹ * t) * U (2⁻¹ * t))) x) := by
  by_cases ht : t = 0
  · simp [ht, h0]
  have hs (z : H) : f (t⁻¹ • z) = t⁻¹ • f z := by
    simpa only [ContinuousLinearMap.coe_restrictScalars'] using
      (f.restrictScalars ℝ).map_smul t⁻¹ z
  rw [smul_apply, smul_apply, hs, smul_inv_smul₀ ht]
  rw [sub_apply, map_sub, mul_apply_eq_comp, add_sub_cancel]

private theorem transport_sum (h : D.WallTransport D' s R α v A U) (x : D.H) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a),
      let t := ℓ v
      let k := U (2⁻¹ * t)
      let c := RegularWeight.chamber a (D.J s) (D.opp s)
      weightedSum R a (RegularWeight.chamber a (D'.J s) (D'.opp s)) ℓ (A ℓ (k x)) =
        A 0 (weightedSum R a c ℓ (k (k x)) +
          weightedSum R a (positivePart α v c) ℓ ((t⁻¹ • (U t - k * k)) x)) := by
  filter_upwards [transport_term h] with ℓ hl
  dsimp only [weightedSum]
  simp only [sum_apply, smul_apply, ← Finset.sum_add_distrib,
    map_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  rw [hl Q hQ x, ← smul_add, map_smul]
  by_cases hp : α ∈ Q
  · simp only [hp, ↓reduceIte, positivePart]
    rw [split_error _ U h.2.2.1 x (ℓ v)]
    rfl
  · simp [hp, positivePart]

private theorem regular_tendsto (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {S : Set (RealTorus Λ)} (hD : D.Regular R S) (hs : s ∈ S) :
    Tendsto (weightedSum R a (RegularWeight.chamber a (D.J s) (D.opp s)))
      (𝓝[regular R a] 0) (𝓝 (D.weight s)) := by
  rw [← (hD.2 s hs).2]
  exact (regularWeight R a hR ha _ _ (hD.2 s hs).1).2.2.2.1

private theorem WallTransport.weight_apply (h : D.WallTransport D' s R α v A U)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hα : α ∈ R) (hv : restrictedRoot a α = v)
    {S S' : Set (RealTorus Λ)} (hD : D.Regular R S) (hD' : D'.Regular R S')
    (hs : s ∈ S) (hs' : s ∈ S') (x : D.H) :
    D'.weight s (A 0 x) = A 0 (D.weight s x) := by
  let l := 𝓝[regular R a] 0
  have hl : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
  have hg := (regularWeight R a hR ha _ _ (hD.2 s hs).1).2.1
  let := FiniteDimensional.complete ℂ D.H
  obtain ⟨F, -, -, ht, -⟩ := banachWeight R a hR ha _ (positive_germ hα hv hg)
  have hv0 : Tendsto (fun ℓ : StrongDual ℝ a => ℓ v) l (𝓝 0) := by
    have he : Continuous (fun ℓ : StrongDual ℝ a => ℓ v) := by fun_prop
    simpa using (he.tendsto 0).mono_left hl
  have hk : Tendsto (fun ℓ : StrongDual ℝ a => U (2⁻¹ * ℓ v)) l (𝓝 1) := by
    have hm := hv0.const_mul (2 : ℝ)⁻¹
    rw [mul_zero] at hm
    rw [← h.2.2.1]
    exact h.2.2.2.1.continuousAt.tendsto.comp hm
  have herr := (half_error h.2.2.1 h.2.2.2.1).comp hv0
  have hx : Tendsto (fun _ => x) l (𝓝 x) := tendsto_const_nhds
  have hax := eval_limit (h.1.tendsto.mono_left hl) (eval_limit hk hx)
  have hleft := eval_limit (regular_tendsto hR ha hD' hs') hax
  have hmain := eval_limit (regular_tendsto hR ha hD hs) (eval_limit hk (eval_limit hk hx))
  have hright := ((A 0).continuous.tendsto _).comp
    (hmain.add (eval_limit ht (eval_limit herr hx)))
  have he := tendsto_nhds_unique_of_eventuallyEq hleft hright ((transport_sum h x).filter_mono hl)
  simpa using he

private theorem WallTransport.trace_eq (h : D.WallTransport D' s R α v A U)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hα : α ∈ R) (hv : restrictedRoot a α = v)
    {S S' : Set (RealTorus Λ)} (hD : D.Regular R S) (hD' : D'.Regular R S')
    (hs : s ∈ S) (hs' : s ∈ S') (T : D.H →ₗ[ℂ] D.H) (T' : D'.H →ₗ[ℂ] D'.H)
    (hT : T'.comp (A 0).toLinearMap = (A 0).toLinearMap.comp T) :
    weightedBlock (D'.weight s) T'.toContinuousLinearMap =
      weightedBlock (D.weight s) T.toContinuousLinearMap := by
  obtain ⟨e, he⟩ := h.2.1
  unfold weightedBlock
  rw [← LinearMap.trace_conj' ((D.weight s).comp T.toContinuousLinearMap).toLinearMap e.toLinearEquiv]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change D'.weight s (T' (e x)) = e (D.weight s (T (e.symm (e x))))
  rw [e.symm_apply_apply]
  have he' (z) : e z = A 0 z := DFunLike.congr_fun he z
  have hTx : T' (A 0 x) = A 0 (T x) := DFunLike.congr_fun hT x
  rw [he', he', hTx, h.weight_apply hR ha hα hv hD hD' hs hs']

end WeightBlock

open Schwartz JacquetLanglands

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L L' : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  (C : RationalChambers L e R a) (C' : RationalChambers L' e R a) (τ : TemperedOmega.{u} M)

namespace RationalChambers

set_option maxHeartbeats 800000

/-- All the coefficients of a fixed test have image in every sufficiently small level. -/
private theorem cover_eventually {R₀ : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s}
    {P : InducedAction Λ (rationalPoints X.G) (C.Space τ)} (hP : Induces C.baseChart e τ R₀ P)
    (V : Submodule ℂ (C.Space τ)) (hV : Module.Finite ℂ V) :
    ∃ U ∈ 𝓝 (1 : rationalPoints X.G), ∀ (N : OpenSubgroup (rationalPoints X.G)),
      (N : Set _) ⊆ U → ∀ D S, C.IsWeightBlock τ N D S → V ≤ LinearMap.range D.incl := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hV
  choose K hK using fun f : ↥s => (P.admissible 0).1 ((R₀ 0).symm f.val)
  refine ⟨⋂ f, (K f : Set _), by
    rw [iInter_mem]
    exact fun f => (K f).isOpen.mem_nhds (K f).one_mem, ?_⟩
  intro N hN D S hD
  rw [← hs, Submodule.span_le]
  intro f hf
  let b : ↥s := ⟨f, hf⟩
  apply (hD.2.1.2 f).mpr
  intro x n
  have hn : n.val ∈ K b := Set.mem_iInter.mp (hN n.property) b
  have hfix : P.ρ 0 n.val ((R₀ 0).symm f) = (R₀ 0).symm f := hK b ⟨n.val, hn⟩
  have he := hP.1 0 n.val ((R₀ 0).symm f) x
  rw [hfix, LinearEquiv.apply_symm_apply] at he
  exact he.symm

private theorem factor_eventually {R₀ : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s}
    {P : InducedAction Λ (rationalPoints X.G) (C.Space τ)} (hP : Induces C.baseChart e τ R₀ P)
    (hpoly : P.CompactPolynomial) (f : SchwartzBruhat (rationalPoints X.G)) :
    ∃ U ∈ 𝓝 (1 : rationalPoints X.G), ∀ (N : OpenSubgroup (rationalPoints X.G)),
      (N : Set _) ⊆ U → ∀ D S, C.IsWeightBlock τ N D S →
      ∀ s, ∃ T : C.Space τ →ₗ[ℂ] D.H, (P.integrated X.D.dg s f).val = D.incl.comp T := by
  obtain ⟨A, hA⟩ := PolynomialIntegration.polynomial P X.D.dg hpoly (tsupport f) f.hasCompactSupport
  obtain ⟨T, hT⟩ := hA f (subset_tsupport f)
  let V (y : Λ) := (T y).val.range
  have hV : Module.Finite ℂ (⨆ y ∈ A, V y : Submodule ℂ (C.Space τ)) :=
    Module.Finite.of_fg (Submodule.fg_biSup A V fun _ _ => Submodule.FG.of_finite)
  obtain ⟨U, hU, h⟩ := cover_eventually C τ hP _ hV
  refine ⟨U, hU, fun N hN D S hD s => ?_⟩
  have hj := LinearMap.ker_eq_bot.mpr D.inj
  refine ⟨∑ y ∈ A, phase y s • D.incl.leftInverse.comp (T y).val, ?_⟩
  rw [hT]
  apply LinearMap.ext
  intro x
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hm : (T y).val x ∈ LinearMap.range D.incl :=
    h N hN D S hD ((le_iSup₂ (f := fun z (_ : z ∈ A) => V z) y hy) (LinearMap.mem_range_self _ x))
  obtain ⟨z, hz⟩ := hm
  rw [← hz, LinearMap.leftInverse_apply_of_inj hj]

private theorem eval_on_block {W : RealTorus Λ → Module.End ℂ (C.Space τ)} (hW : C.IsWeight τ W)
    {P : InducedAction Λ (rationalPoints X.G) (C.Space τ)}
    {N D S} (hD : C.IsWeightBlock τ N D S) (s : RealTorus Λ) (f : SchwartzBruhat (rationalPoints X.G))
    (T : C.Space τ →ₗ[ℂ] D.H) (hf : (P.integrated X.D.dg s f).val = D.incl.comp T) :
    P.weightedCharacter X.D.dg W s f =
      weightedBlock (D.weight s) (T.comp D.incl).toContinuousLinearMap := by
  rw [InducedAction.weightedCharacter_eq_trace]
  refine FiniteRankEnd.trace_eq_of_factorization _ ((D.weight s).toLinearMap.comp T) D.incl ?_
  change (W s).comp (P.integrated X.D.dg s f).val = _
  rw [hf]
  exact LinearMap.ext fun x => hW N D S hD s (T x)

section Comparison
variable [CharZero F]

private theorem adjacent_eq (hB : BlockRegularityStatement.{u,v,r})
    (hA : AdjacentTransportStatement.{u,v,r}) (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (hp : C'.A.parabolic = C.A.parabolic) (he : C'.realize = C.realize)
    {α : B} (hα : α ∈ R) {v : a} (hv : restrictedRoot a α = v)
    (hadj : IsAdjacentAlong R a C.A.base.val C'.A.base.val v)
    {J J' : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J) (hJ' : C'.IsWeightedFamily J') :
    J = J' := by
  funext τ s
  apply LinearMap.ext
  intro f
  have hc := ((rationalWeightedCharacter_of_blockRegularity.{u,v,0,r} hB C hΛ hX).2.2 J hJ).1 τ f
  have hc' := ((rationalWeightedCharacter_of_blockRegularity.{u,v,0,r} hB C' hΛ hX).2.2 J' hJ').1 τ f
  obtain ⟨R₀, P, W, hR, hP, hW, h⟩ := hJ τ
  obtain ⟨R₁, P', W', hR', hP', hW', h'⟩ := hJ' τ
  have hpoly := (((twistedInduction.{u,v,0} C.baseChart e τ hX hΛ).2 R₀ hR).2 P hP).2.2.2.1
  have hpoly' := (((twistedInduction.{u,v,0} C'.baseChart e τ hX hΛ).2 R₁ hR').2 P' hP').2.2.2.1
  obtain ⟨U, hu, hU⟩ := factor_eventually C τ hP hpoly f
  obtain ⟨V, hv', hV⟩ := factor_eventually C' τ hP' hpoly' f
  obtain ⟨N, D, S, hN, hD, -⟩ := C.hasCofinalWeights τ hB hΛ _
    (inter_mem (inter_mem hu hv') (C'.A.openCompact.mem_nhds C'.baseChart.L.chart.K.one_mem))
  obtain ⟨D', S', hD'⟩ := (hB C' τ hΛ).1 N (fun _ hn => (hN hn).2)
  have hd := hA C C' hΛ hX hp he α hα v hv hadj τ N D S D' S' hD hD' R₀ P R₁ P' hR hP hR' hP'
  refine Set.EqOn.closure ?_ hc.2 hc'.2 (hd s)
  rintro t ⟨ht, ht', A, Z, hZ, hT⟩
  obtain ⟨T, htf⟩ := hU N (fun _ hn => (hN hn).1.1) D S hD t
  obtain ⟨T', htf'⟩ := hV N (fun _ hn => (hN hn).1.2) D' S' hD' t
  dsimp only
  rw [h, h', eval_on_block C τ hW hD t f T htf, eval_on_block C' τ hW' hD' t f T' htf']
  exact (hZ.trace_eq C.A.roots C.A.flat hα hv hD.2.2.2.2.2.2.2 hD'.2.2.2.2.2.2.2 ht ht'
    _ _ (hT f T T' htf htf')).symm

end Comparison

open TraceFormula.Local

private theorem projection_eq (T : ↥(parabolics R a)) :
    Weighted.leviHeightLinear (C.chart T).L = Weighted.leviHeightLinear L.L := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext χ
  change x.val (Weighted.leviFixedCharacter (C.chart T).L χ) = x.val (Weighted.leviFixedCharacter L.L χ)
  apply congrArg x.val
  apply Subtype.ext
  exact congrArg (fun i => characterRestrict i χ.val) (C.inclusions T)

private theorem height_eq (T : ↥(parabolics R a)) :
    Weighted.leviHeight (C.chart T).L = Weighted.leviHeight L.L := by
  have hz : (C.chart T).L.z = L.L.z := by
    have h : (C.chart T).L.chart.j 1 = L.L.chart.j 1 := congrFun (C.origins T) 1
    simpa only [(C.chart T).L.origin, L.L.origin, map_one, one_mul] using h
  funext y
  rw [Weighted.leviHeight, Weighted.leviHeight, C.projection_eq T, hz]

private theorem phi_iff (hp : C'.A.parabolic = C.A.parabolic)
    (σ : Measure (RealTorus Λ)) (J : RationalFamily.{u} X M Λ) (Φ : PhiMap X M) :
    IsRationalPhi L e σ J Φ ↔ IsRationalPhi L' e σ J Φ := by
  have hh : Weighted.leviHeight L.L = Weighted.leviHeight L'.L := by
    rw [← C.height_eq C.A.base, ← C'.height_eq C.A.base]
    change Weighted.leviHeight (C.A.parabolic _) = Weighted.leviHeight (C'.A.parabolic _)
    rw [hp]
  simp only [IsRationalPhi, hh]

private def newHeights (T : ↥(parabolics R a)) : ArthurHeights X.α M.α R a where
  base := T
  parabolic := C.A.parabolic
  sameLevi i := (C.A.sameLevi i).trans (C.A.sameLevi T).symm
  sameSpace i := (C.A.sameSpace i).trans (C.A.sameSpace T).symm
  sameCompact i := (C.A.sameCompact i).trans (C.A.sameCompact T).symm
  openCompact := by rw [C.A.sameCompact T]; exact C.A.openCompact
  factor := C.A.factor
  project := C.A.project
  height := C.A.height
  height_eq := C.A.height_eq
  roots := C.A.roots
  flat := C.A.flat
  covers P hi hj := C.A.covers P (hi.trans (C.A.sameLevi T)) (hj.trans (C.A.sameSpace T))
  maximal := by rw [C.A.sameCompact T]; exact C.A.maximal
  onto := C.A.onto
  invariant := C.A.invariant
  positive := C.A.positive

private def rebase (T : ↥(parabolics R a)) : RationalChambers (C.chart T) e R a where
  A := C.newHeights T
  measures := C.measures
  inclusions i := (C.inclusions i).trans (C.inclusions T).symm
  origins i := (C.origins i).trans (C.origins T).symm
  baseRadical := rfl
  distinct := C.distinct
  realize := C.realize
  relative x := by rw [C.projection_eq T]; exact C.relative x
  agrees := C.agrees
  chambers := C.chambers
  contracts m hm hfix hreg Q hQ u := by
    have hi : (C.chart T).L.chart.i m = L.L.chart.i m := by
      rw [(C.chart T).L.points, L.L.points]
      exact congrArg (fun i => rationalPoints.map i m) (C.inclusions T)
    rw [hi]
    exact C.contracts m hm hfix hreg Q hQ u

private theorem same_base (hb : C'.A.base = C.A.base) (hp : C'.A.parabolic = C.A.parabolic)
    (he : C'.realize = C.realize) (J : RationalFamily.{u} X M Λ) :
    C'.IsWeightedFamily J ↔ C.IsWeightedFamily J := by
  rcases C with ⟨⟨⟨b, p, _⟩, _⟩, _, _, _, _, _, i, _⟩
  rcases C' with ⟨⟨⟨b', p', _⟩, _⟩, _, _, _, _, _, i', _⟩
  dsimp only at hb hp he
  subst b' p' i'
  rfl

private theorem constant_of_adjacent (hR : IsRootSet R) (c : ↥(parabolics R a) → ℂ)
    (h : ∀ P Q : ↥(parabolics R a), ∀ α ∈ R, ∀ v : a, restrictedRoot a α = v →
      IsAdjacentAlong R a P.val Q.val v → c P = c Q) (P Q : ↥(parabolics R a)) : c P = c Q := by
  let d (S : Finset B) (_ : StrongDual ℝ a) := if hS : S ∈ parabolics R a then c ⟨S, hS⟩ else 0
  have hd : IsFamily R a d := by
    refine ⟨fun _ _ => contDiff_const, ?_⟩
    intro S hS T hT v hv ℓ _
    obtain ⟨α, hα, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.1).1
    have hRα : α ∈ R := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hα
    simp only [d, dite_eq_left hS, dite_eq_left hT]
    exact h ⟨S, hS⟩ ⟨T, hT⟩ α hRα v he hv
  obtain ⟨x, hx, hx'⟩ := mem_parabolics_iff.mp P.property
  obtain ⟨y, hy, hy'⟩ := mem_parabolics_iff.mp Q.property
  have he := family_eq_of_protected_signs hR hd (fun _ => False) hx hy (by simp) 0 (by simp)
  rw [← hx', ← hy'] at he
  simpa only [d, dite_eq_left P.property, dite_eq_left Q.property] using he

private theorem family_eq [CharZero F] (hB : BlockRegularityStatement.{u,v,r})
    (hA : AdjacentTransportStatement.{u,v,r}) (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (hp : C'.A.parabolic = C.A.parabolic) (he : C'.realize = C.realize)
    {J J' : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J) (hJ' : C'.IsWeightedFamily J') :
    J = J' := by
  have hw : RationalWeightedCharacterStatement.{u,v,0,r} :=
    rationalWeightedCharacter_of_blockRegularity hB
  choose K hK using fun T => (hw (C.rebase T) hΛ hX).2.1.exists
  have h₀ : K C.A.base = J := (hw C hΛ hX).2.1.unique
    ((same_base C (C.rebase C.A.base) rfl rfl rfl _).mp (hK _)) hJ
  have h₁ : K C'.A.base = J' := (hw C' hΛ hX).2.1.unique
    ((same_base C' (C.rebase C'.A.base) rfl hp.symm he.symm _).mp (hK _)) hJ'
  rw [← h₀, ← h₁]
  funext τ s
  apply LinearMap.ext
  intro f
  apply constant_of_adjacent C.A.roots (fun T => K T τ s f)
  intro P Q α hα v hv hPQ
  rw [adjacent_eq (C.rebase P) (C.rebase Q) hB hA hΛ hX rfl rfl hα hv hPQ (hK P) (hK Q)]

end RationalChambers

/-- The adjacent operator identities transport the weight through a gallery.
The affine height projection only uses the common embedding and origin. -/
theorem changeParabolicReduction : ChangeParabolicReductionStatement.{u,v,r} := by
  intro hB hZ hA F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C hΛ hX
  refine ⟨fun T => ⟨C.rebase T, rfl, rfl, rfl⟩, ?_⟩
  intro L' C' hp he J hJ
  suffices H : C'.IsWeightedFamily J ∧ ∀ J', C'.IsWeightedFamily J' → J' = J from
    ⟨H.1, H.2, fun σ _ _ Φ => C.phi_iff C' hp σ J Φ⟩
  by_cases hm : AdmissibleCharacter M
  · have hX' := (hZ L hX).2.1 hm
    have hu := (rationalWeightedCharacter_of_blockRegularity.{u,v,0,r} hB C' hΛ hX').2.1
    obtain ⟨J', hJ'⟩ := hu.exists
    have h := C.family_eq C' hB hA hΛ hX' hp he hJ hJ'
    rw [h]
    exact ⟨hJ', fun _ hK => hu.unique hK hJ'⟩
  · have hz := (((hZ L hX).2.2 hm).2.2.2 e hΛ).2.2.2 C |>.2 J
    have hz' := (((hZ L' hX).2.2 hm).2.2.2 e hΛ).2.2.2 C' |>.2
    rw [hz.mp hJ]
    exact ⟨(hz' _).mpr rfl, fun _ h => (hz' _).mp h⟩

end Langlands.Stabilization.Local.WeightedPadic
