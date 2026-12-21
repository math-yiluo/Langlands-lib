import Langlands.Endoscopy.CoTempered.PointIntegralBridge
import Langlands.Representation.Plancherel.ConditionalParabolicIntertwiningProof

/-! # Restriction of the common denominator to an exponential line -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter _root_.Topology
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Plancherel.StandardIntertwining Aubert.General
open Plancherel.UnramifiedOperatorFamily

universe g r u v₀ i j

namespace PointIntegral

/-- Identity principle on the initial half-plane, for arbitrary algebraic carriers. -/
theorem extend {V : Type j} [AddCommGroup V] [Module ℂ V] {f g : ℂ → V}
    (hf : ∀ l : Module.Dual ℂ V, AnalyticOnNhd ℂ (fun s => l (f s)) Set.univ)
    (hg : ∀ l : Module.Dual ℂ V, AnalyticOnNhd ℂ (fun s => l (g s)) Set.univ)
    (C : ℝ) (he : ∀ s : ℂ, C < s.re → f s = g s) (s : ℂ) : f s = g s := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  let z : ℂ := C + 1
  have ho : IsOpen {t : ℂ | C < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : C < z.re := by simp [z]
  refine (hf l).eqOn_of_preconnected_of_eventuallyEq (hg l) isPreconnected_univ
    (Set.mem_univ z) ?_ (Set.mem_univ s)
  filter_upwards [ho.mem_nhds hz] with t ht
  exact congrArg l (he t ht)

section
variable {M : Type u} [Group M] [TopologicalSpace M] {I : Type i}
  {ν : I → (M →* ℝ≥0ˣ)} (χ : ℂ → unramifiedCharacters ν)

theorem regular (h : ∀ m, AnalyticOnNhd ℂ (fun s => ((χ s).val m : ℂ)) Set.univ)
    (b : unramifiedRegularFunctions ν) : AnalyticOnNhd ℂ (fun s => b.val (χ s)) Set.univ := by
  refine Algebra.adjoin_induction
    (p := fun a _ => AnalyticOnNhd ℂ (fun s => a (χ s)) Set.univ) ?_ ?_ ?_ ?_ b.property
  · rintro _ ⟨m, rfl⟩
    exact h m
  · intro c
    exact analyticOnNhd_const
  · intro _ _ _ _ hx hy
    exact hx.add hy
  · intro _ _ _ _ hx hy
    exact hx.mul hy

private theorem numerator {V : Type j} [AddCommGroup V] [Module ℂ V]
    {W : Type v₀} [AddCommGroup W] [Module ℂ W]
    (hχ : ∀ m, ∃ b : ℝ, ∀ s, ((χ s).val m : ℂ) = Complex.exp (s * b))
    {Ω : Set (unramifiedCharacters ν)} (C : ℝ) (hC : ∀ s : ℂ, C < s.re → χ s ∈ Ω)
    (T : Ω → V →ₗ[ℂ] W) (hT : IsRationalOperatorOn Ω T) :
    ∃ (d : ℂ → ℂ) (L : ℂ → V →ₗ[ℂ] W), AnalyticOnNhd ℂ d Set.univ ∧
      (∀ s : ℂ, C < s.re → d s ≠ 0) ∧
      (∀ f (l : Module.Dual ℂ W), AnalyticOnNhd ℂ (fun s => l (L s f)) Set.univ) ∧
      ∀ (s : ℂ) (hs : C < s.re) f, (d s)⁻¹ • L s f = T ⟨χ s, hC s hs⟩ f := by
  obtain ⟨b, hb, hp⟩ := hT
  have ha (m : M) : AnalyticOnNhd ℂ (fun s => ((χ s).val m : ℂ)) Set.univ := by
    obtain ⟨c,hc⟩ := hχ m
    rw [funext hc]
    exact (analyticOnNhd_id.mul analyticOnNhd_const).cexp
  have hex (f : V) : ∃ F : ℂ → W,
      (∀ l : Module.Dual ℂ W, AnalyticOnNhd ℂ (fun s => l (F s)) Set.univ) ∧
      ∀ (s : ℂ) (hs : C < s.re), F s = b.val (χ s) • T ⟨χ s, hC s hs⟩ f := by
    obtain ⟨n, a, v, hv⟩ := hp f
    refine ⟨fun s => ∑ i, (a i).val (χ s) • v i, ?_, fun s hs => (hv ⟨χ s, hC s hs⟩).symm⟩
    intro l
    simp only [_root_.map_sum, map_smul, smul_eq_mul]
    exact Finset.analyticOnNhd_fun_sum _ fun i _ => (regular χ ha (a i)).mul analyticOnNhd_const
  choose F hF he using hex
  let L (s : ℂ) : V →ₗ[ℂ] W :=
    { toFun := fun f => F f s
      map_add' := fun f g => extend (hF (f+g)) (g := fun t => F f t + F g t)
        (fun l => by simp only [map_add]; exact (hF f l).add (hF g l)) C
        (fun t ht => by rw [he _ t ht, he _ t ht, he _ t ht, map_add, smul_add]) s
      map_smul' := fun c f => extend (hF (c • f)) (g := fun t => c • F f t)
        (fun l => by simp only [map_smul, smul_eq_mul]; exact analyticOnNhd_const.mul (hF f l)) C
        (fun t ht => by rw [he _ t ht, he _ t ht, map_smul, smul_comm]) s }
  refine ⟨_, L, regular χ ha b, fun s hs => hb ⟨χ s, hC s hs⟩, hF, ?_⟩
  intro s hs f
  change (b.val (χ s))⁻¹ • F f s = _
  rw [he f s hs, inv_smul_smul₀ (hb ⟨χ s, hC s hs⟩)]
end

section
variable {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
  [NonarchimedeanGroup X] {K₀ : OpenSubgroup X} {Y : Series.{g,r,0} ℂ K₀}
  {w : Lift Y.D Y.D} [MeasurableSpace (WeylQuotient Y.D.N w.pullback.N 1)]
  {vol : Measure (WeylQuotient Y.D.N w.pullback.N 1)}
  {H : Type u} [Group H] [TopologicalSpace H]
  [LocallyCompactSpace H] [NonarchimedeanGroup H] {P M U U' : Subgroup H}
  {h : IsSemidirectDecomposition P M U} {hU : IsClosed (U : Set H)}
  {K : OpenSubgroup H} {I : Type u} {ν : I → (M →* ℝ≥0ˣ)}
  {χ : ℂ → unramifiedCharacters ν} {π : SmoothRep.{0,u,v₀} ℂ M}
  [MeasurableSpace (QuotientSpace (U := U) U')]
  {qν : Measure (QuotientSpace (U := U) U')}
  (D : PointRestriction Y w vol h hU K ν χ π qν)

include D in
private theorem transfer (s : ℂ) (f : (Y.induced s).Sec) (v : π)
    (ht : HarmonicAnalysis.SmoothWeakIntegral.HasIntegral
      (π.twist (χ s).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (χ s))).representation qν
      (integrand h hU U' (π.twist (χ s).val.toMonoidHom
        (unramifiedCharacter_isOpen_ker ν (χ s))) 1 (D.restrict s f)) v) :
    HasWeylIntegral (Y.family s) Y.D.N w.pullback.N 1 vol f.1.1 1 (D.value v) := by
  let F := integrand h hU U' (π.twist (χ s).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker ν (χ s))) 1 (D.restrict s f)
  refine ⟨fun q => D.value (F (D.quotient q)), ?_, ?_⟩
  · intro y
    obtain ⟨u,hu,he⟩ := D.representatives y
    dsimp only
    rw [hu]
    change D.value ((D.restrict s f).1.1 (u.val * 1)) = _
    rw [mul_one, D.eval, he, inv_one, one_mul, mul_one]
  intro l
  obtain ⟨l',hl⟩ := D.tests s l
  simp_rw [← hl]
  refine ⟨D.measure.integrable_comp_of_integrable (ht l').1, ?_⟩
  have hm : AEStronglyMeasurable (fun x => l'.val (F x)) (Measure.map D.quotient vol) := by
    rw [D.measure.map_eq]
    exact (ht l').1.aestronglyMeasurable
  rw [← integral_map D.measure.measurable.aemeasurable hm, D.measure.map_eq]
  exact (ht l').2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem restrictLine {P' : Subgroup H}
    (hδ : IsUnimodularModulus U hU) (hP : IsClosed (P : Set H)) (hK : IsCompact (K : Set H))
    (hPK : ∀ g : H, ∃ p : P, ∃ k : K, g = (p : H) * (k : H))
    (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
    (h' : IsSemidirectDecomposition P' M U') (hU' : IsClosed (U' : Set H))
    (hδ' : IsUnimodularModulus U' hU') (hP' : IsClosed (P' : Set H))
    (hP'K : ∀ g : H, ∃ p : P', ∃ k : K, g = (p : H) * (k : H))
    (hr' : Continuous h'.projection)
    [MeasurableSpace U'] [BorelSpace U']
    [MeasurableSpace (U.subgroupOf U')] [BorelSpace (U.subgroupOf U')]
    [BorelSpace (QuotientSpace (U := U) U')] [T2Space H]
    (μU' : Measure U') (μI : Measure (U.subgroupOf U'))
    [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
    [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
    (hqν : QuotientIntegration.IsCompatible (U.subgroupOf U') μU' μI qν)
    (hM : IsClosed (M : Set H)) (hsq : SquaredModulusCompatibility h hU h' hU')
    (R : PointRestriction Y w vol h hU K ν χ π qν)
    (hχ : ∀ m, ∃ b : ℝ, ∀ s, ((χ s).val m : ℂ) = Complex.exp (s * b))
    {Ω : Set (unramifiedCharacters ν)} (C : ℝ) (hC : ∀ s : ℂ, C < s.re → χ s ∈ Ω)
    (hfull : ∀ z : Ω, domain h hU U'
      (π.twist z.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z.val)) qν = ⊤)
    (hrat : StandardCompactRationalOn h hU hδ K hP hK hPK ν hν hr
      h' hU' hδ' hP' hP'K hr' qν μU' μI hqν hM hsq Ω π hfull) : PointIntegral Y w vol := by
  let E := fun s => unramifiedLeviInductionCompactEquiv h hU hδ K hP hK hPK ν hν hr (χ s) π
  let i := (E 0).toLinearMap.comp ((R.restrict 0).comp (Y.picture 0).toLinearEquiv.symm.toLinearMap)
  have hi (s : ℂ) (f : (Y.induced s).Sec) : i (Y.picture s f) = E s (R.restrict s f) := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    apply R.value.injective
    change R.value ((R.restrict 0 (Y.chart s 0 f)).1.1 k.val) =
      R.value ((R.restrict s f).1.1 k.val)
    rw [R.eval, R.eval]
    exact Y.chart_eval s 0 f ⟨_, R.compact k⟩
  let e : CompactInductionPicture h' K π →ₗ[ℂ] Y.A :=
    { toFun := fun f => R.value (f.1.1 1)
      map_add' := fun f g => map_add R.value _ _
      map_smul' := fun c f => map_smul R.value c _ }
  obtain ⟨d,L,hd,hn,ha,he⟩ := numerator χ hχ C hC _ hrat
  refine ⟨C, d, fun s => e.comp ((L s).comp i), hd, hn,
    fun f l => ha (i f) (l.comp e), ?_⟩
  intro s hs f
  simp only [LinearMap.comp_apply, ← map_smul, he s hs, hi]
  have ht := standardCompactOperator_spec h hU hδ K hP hK hPK ν hν hr
    h' hU' hδ' hP' hP'K hr' qν μU' μI hqν hM hsq (χ s) π (hfull ⟨χ s, hC s hs⟩)
    (E s (R.restrict s f)) 1
  dsimp only [E] at ht
  rw [LinearEquiv.symm_apply_apply] at ht
  let E' := unramifiedLeviInductionCompactEquiv h' hU' hδ' K hP' hK hP'K ν hν hr' (χ s) π
  let v := standardCompactOperator h hU hδ K hP hK hPK ν hν hr h' hU' hδ' hP' hP'K hr'
    qν μU' μI hqν hM hsq (χ s) π (hfull ⟨χ s, hC s hs⟩) (E s (R.restrict s f))
  have hx := congrArg e (E'.apply_symm_apply v)
  change HasWeylIntegral _ _ _ _ _ _ _ (e v)
  rw [← hx]
  exact transfer R s f ((E'.symm v).1.1 (1 : H)) ht
end
end PointIntegral

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

set_option maxHeartbeats 4800000 in
theorem pointIntegralBridge : PointIntegralBridgeStatement.{g,r,u,v₀} := by
  intro X _ _ _ _ K₀ Y w _ vol hmodel
  obtain ⟨F, instF, instV, instT, instL, G, hG, instC, instN, instT2, A, M, P, P', Q, U,
    U', V, instA, instM, p, l, p', l', a, n, n', q, v, r₁, r₂, hℓ, hn, hn', hQ, hv, instW,
    h, hU, h', hU', hP, hP', K, hK, hPK, hP'K, hr, hr', ms1, b1, ms2, b2, ms3, b3,
    qν, μU', μI, hu1, hu2, hu3, hi1, hi2, hi3, hqν, π, ha, hl, χ, hχ, ⟨c,hc,hroot⟩, ⟨D⟩⟩ := hmodel
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨hδ,hδ',hsq,R,_,_,_,hfull,hrat,_⟩ := conditionalParabolicIntertwining.{u,v₀,v₀}
    F G hG A M P P' Q U U' V p l p' l' a n n' q v r₁ r₂ hℓ hn hn' hQ hv
    h hU h' hU' hP hP' K hK hPK hP'K hr hr' qν μU' μI hqν π ha hl
  refine PointIntegral.restrictLine hδ hP hK hPK (continuous_parabolicLeviRationalNormCharacters r₁)
    hr h' hU' hδ' hP' hP'K hr' μU' μI hqν (isClosed_parabolicLeviPointSubgroup r₁)
    hsq D hχ (max 0 (R / c)) ?_ hfull hrat
  intro s hs
  apply subset_unramifiedTwistOrbitSaturation
  apply (mem_parabolicPointUnramifiedIntertwiningRegion r₁ r₂ hℓ hn hQ hv _ R (χ s)).mpr
  intro α hα h₁ h₂
  obtain ⟨hs₀,hsR⟩ := max_lt_iff.mp hs
  exact lt_of_lt_of_le ((div_lt_iff₀' hc).mp hsR) (hroot s hs₀.le α hα h₁ h₂)

end Langlands.Endoscopy.CoTempered.MainDiagram
