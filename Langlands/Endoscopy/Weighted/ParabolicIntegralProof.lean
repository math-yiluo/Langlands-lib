import Langlands.Endoscopy.Weighted.ParabolicIntegral

/-! # Integration of a separated weight in parabolic coordinates: proof

The theorem `parabolicIntegral` proves `ParabolicIntegralStatement`. The test
property of `ParabolicMeasures.compactConstant` follows the support and
compact-tube arguments for `ParabolicChart.constant`. The weighted identity pulls
the ambient quotient integral back along `ParabolicChart.quotientMeasure`, applies
Fubini and computes each inner integral by the commutator change of variables.
See the paired Markdown.
-/

noncomputable section
open MeasureTheory Filter Topology Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

namespace ParabolicMeasures

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} (D : ParabolicMeasures B C A H)

/-- The separated constant term vanishes off the first projection of
`conjPreimage (tsupport f)`. -/
theorem compactConstant_eq_zero (ω : G →* ℂˣ) (c : D.P.K → ℂ) (f : SchwartzBruhat X) {y : Y}
    (hy : y ∉ Prod.fst '' D.P.conjPreimage (tsupport (f : X → ℂ))) :
    D.compactConstant ω c f y = 0 := by
  simp only [compactConstant, D.P.integrand_eq_zero f hy, zero_mul, integral_zero]

/-- The separated constant term has compact support. -/
theorem hasCompactSupport_compactConstant [T2Space Y] (ω : G →* ℂˣ) (c : D.P.K → ℂ)
    (f : SchwartzBruhat X) : HasCompactSupport (D.compactConstant ω c f) :=
  HasCompactSupport.intro ((D.P.isCompact_conjPreimage f.hasCompactSupport).image continuous_fst)
    fun _ hy => D.compactConstant_eq_zero ω c f hy

/-- A compact-tube argument proves local constancy of the separated constant term. -/
theorem isLocallyConstant_compactConstant (ω : G →* ℂˣ) (c : D.P.K → ℂ)
    (f : SchwartzBruhat X) : IsLocallyConstant (D.compactConstant ω c f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y₀
  have : CompactSpace D.P.K := isCompact_iff_compactSpace.mp D.P.compact
  have hQ := D.P.isCompact_conjPreimage f.hasCompactSupport
  have hK : IsCompact
      ((Prod.snd '' D.P.conjPreimage (tsupport (f : X → ℂ))) ×ˢ (Set.univ : Set D.P.K)) :=
    (hQ.image continuous_snd).prod isCompact_univ
  have he : ∀ᶠ y in 𝓝 y₀,
      ∀ q ∈ (Prod.snd '' D.P.conjPreimage (tsupport (f : X → ℂ))) ×ˢ (Set.univ : Set D.P.K),
        f (B.conj q.2.val (B.right (D.P.j y) q.1.val)) =
          f (B.conj q.2.val (B.right (D.P.j y₀) q.1.val)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q _
    have h₁ : IsLocallyConstant fun r : Y × (D.P.U × D.P.K) =>
        f (B.conj r.2.2.val (B.right (D.P.j r.1) r.2.1.val)) :=
      f.locallyConstant.comp_continuous D.P.continuous_conjRight
    have h₂ : IsLocallyConstant fun r : Y × (D.P.U × D.P.K) =>
        f (B.conj r.2.2.val (B.right (D.P.j y₀) r.2.1.val)) :=
      f.locallyConstant.comp_continuous
        (D.P.continuous_conjRight.comp (continuous_const.prodMk continuous_snd))
    filter_upwards [h₁.eventually_eq (y₀, q), h₂.eventually_eq (y₀, q)] with r hr hr'
    exact hr.trans hr'.symm
  filter_upwards [he] with y hy
  have hpt : ∀ q : D.P.U × D.P.K, f (B.conj q.2.val (B.right (D.P.j y) q.1.val)) =
      f (B.conj q.2.val (B.right (D.P.j y₀) q.1.val)) := by
    intro q
    by_cases hq : q.1 ∈ Prod.snd '' D.P.conjPreimage (tsupport (f : X → ℂ))
    · exact hy q ⟨hq, Set.mem_univ _⟩
    · have h₁ : f (B.conj q.2.val (B.right (D.P.j y) q.1.val)) = 0 := by
        by_contra h
        exact hq ⟨(y, q.1), D.P.mem_conjPreimage_tsupport f q.2 h, rfl⟩
      have h₂ : f (B.conj q.2.val (B.right (D.P.j y₀) q.1.val)) = 0 := by
        by_contra h
        exact hq ⟨(y₀, q.1), D.P.mem_conjPreimage_tsupport f q.2 h, rfl⟩
      rw [h₁, h₂]
  simp only [compactConstant, hpt]

end ParabolicMeasures

/-- The separated compact coefficient preserves Schwartz–Bruhat tests, and the
commutator Jacobian times the ambient weighted orbital integral equals the Levi
weighted orbital integral of the separated constant term. -/
theorem parabolicIntegral : ParabolicIntegralStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C A H D ω hω c hc f g
  refine ⟨⟨D.isLocallyConstant_compactConstant ω c f,
    D.hasCompactSupport_compactConstant ω c f⟩, ?_⟩
  intro p hl hr a hJ hU hH v w hv hw hsep F L hF
  let : SecondCountableTopology D.P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology D.P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  let : CompactSpace D.P.K := isCompact_iff_compactSpace.mp D.P.compact
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : D.l.ν.Regular := D.l.compat.regular
  have hν := D.P.quotientMeasure D.dg D.dm D.iwasawa A H D.l D.r D.e D.he D.hp
  have huk : Continuous D.P.uk := by unfold ParabolicChart.uk; fun_prop
  set q := quotientProductMap A H D.P.i D.P.uk (fun a => D.he a ▸ (D.e a).property) with hq
  have hqm : Measurable q :=
    (continuous_quotientProductMap A H D.P.i D.P.uk huk _).measurable
  have hFm : AEStronglyMeasurable F D.r.ν := hF.aestronglyMeasurable
  rw [hν] at hF hFm
  have hfi : Integrable (F ∘ q) (D.l.ν.prod (D.P.du.prod D.P.dk)) :=
    (integrable_map_measure hFm hqm.aemeasurable).mp hF
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
  have hconj : Continuous (fun z : G × X => B.conj z.1 z.2) :=
    ParabolicChart.continuous_conj B D.P.ambient
  have key : ∀ x : LeftQuotient A,
      ∫ s, F (q (x, s)) ∂(D.P.du.prod D.P.dk) = (a : ℂ)⁻¹ * L x := by
    intro x
    induction x using Quotient.inductionOn with
    | h m =>
      let h : D.P.U × D.P.K → ℂ := fun s =>
        f (B.conj s.2.val (B.right (D.P.j (C.conj m p)) s.1.val)) * (ω s.2.val : ℂ) * c s.2
      have hg : Continuous h :=
        ((f.continuous.comp (hconj.comp ((continuous_subtype_val.comp continuous_snd).prodMk
          (D.P.ambient.continuous_right.comp (continuous_const.prodMk
            (continuous_subtype_val.comp continuous_fst)))))).mul
          (hω.comp (continuous_subtype_val.comp continuous_snd))).mul (hc.comp continuous_snd)
      have hcm : Measurable (D.P.commutator (C.conj m p)) :=
        (((D.P.adU (C.conj m p)).symm.continuous.comp continuous_inv).mul
          continuous_id).measurable
      have h1 : ∀ s : D.P.U × D.P.K, F (q (Quotient.mk _ m, s)) =
          (ω (D.P.i m) : ℂ) * v m * h (Prod.map (D.P.commutator (C.conj m p)) id s) := by
        intro s
        have h0 : F (q (Quotient.mk _ m, s)) =
            f (B.conj (D.P.i m * (s.1.val * s.2.val)) (D.P.j p)) *
              (ω (D.P.i m * (s.1.val * s.2.val)) : ℂ) * w (D.P.i m * (s.1.val * s.2.val)) :=
          rfl
        have hu : ω s.1.val = 1 := hU s.1.property
        rw [h0]
        by_cases hz : f (B.conj (D.P.i m * (s.1.val * s.2.val)) (D.P.j p)) = 0
        · have hz' := hz
          rw [D.P.conj_iuk] at hz'
          simp only [h, Prod.map_fst, Prod.map_snd, id, hz, hz', zero_mul, mul_zero]
        · rw [hsep m s.1 s.2 hz, D.P.conj_iuk, map_mul, map_mul, hu, one_mul, Units.val_mul]
          simp only [h, Prod.map_fst, Prod.map_snd, id]
          ring
      have h2 : ∫ s, h (Prod.map (D.P.commutator (C.conj m p)) id s) ∂(D.P.du.prod D.P.dk) =
          ((a : ℝ) : ℂ)⁻¹ * ∫ s, h s ∂(D.P.du.prod D.P.dk) := by
        rw [← integral_map (hcm.prodMap measurable_id).aemeasurable hg.aestronglyMeasurable,
          ← Measure.map_prod_map _ _ hcm measurable_id, (hJ.2 m).1, Measure.map_id,
          Measure.prod_smul_left, integral_smul_measure]
        simp [ENNReal.toReal_inv, Complex.real_smul]
      simp_rw [h1]
      rw [integral_const_mul, h2]
      have h3 : L (Quotient.mk _ m) =
          (∫ s, h s ∂(D.P.du.prod D.P.dk)) * (ω (D.P.i m) : ℂ) * v m := rfl
      rw [h3]
      ring
  have hL : ∀ x, (a : ℂ) * ∫ s, F (q (x, s)) ∂(D.P.du.prod D.P.dk) = L x := by
    intro x
    rw [key x, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  refine ⟨(hfi.integral_prod_left.const_mul (a : ℂ)).congr (Eventually.of_forall hL), ?_⟩
  rw [hν, integral_map hqm.aemeasurable hFm, integral_prod (fun s => F (q s)) hfi,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hL)

end Langlands.Endoscopy.Weighted.Unramified
