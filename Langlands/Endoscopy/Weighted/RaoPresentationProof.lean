import Langlands.Endoscopy.Weighted.RaoPresentation
import Langlands.Endoscopy.Weighted.RaoChartProof
import Langlands.Endoscopy.Weighted.RaoQuotientProof

/-! # Unipotent coordinates on the moving orbit and its reference parabolic: proof -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {D : ParabolicMeasures B C A H}

private local instance : MeasurableSpace F := borel F

namespace RaoModel
variable {U : RaoData.{t,m} R} {P : MovingOrbit F I B H}
  {V : LeviAverage D U.dy U.ν U.du} (Z : RaoModel U P V)

include Z in
/-- The values of the character as a complex valued function. -/
theorem isLocallyConstant_character : IsLocallyConstant (fun g : G => (P.ω g : ℂ)) :=
  Z.character.comp Units.val

/-- The right orbit map through the origin is a homeomorphism. -/
def rightHomeomorph : G ≃ₜ X :=
  (B.rightChart Z.origin).toHomeomorphOfContinuousOpen
    (D.P.ambient.continuous_right.comp (continuous_const.prodMk continuous_id))
    (D.P.ambient.open_right Z.origin)

theorem isClosedEmbedding_i [IsTopologicalGroup (rationalPoints R.G)] :
    IsClosedEmbedding Z.i :=
  Z.rightHomeomorph.isClosedEmbedding.comp Z.closed

theorem i_mul (g h : rationalPoints R.G) : Z.i (g * h) = B.right (Z.i g) (Z.j h) := by
  simp only [i, map_mul, B.right_mul]

theorem i_conj (n g : rationalPoints R.G) :
    Z.i (n⁻¹ * g * n) = B.conj (Z.j n) (Z.i g) := by
  rw [i, i, TwistedSpace.conj, ← map_inv, ← B.commute, Z.central, ← B.right_mul, ← B.right_mul,
    map_mul, map_mul, mul_assoc]

include Z in
/-- The character composed with the Levi embedding descends to the Levi quotient. -/
theorem measurable_coeff : Measurable (coeff (P := P) (U := U) (V := V)) := by
  let φ : LeftQuotient A → ℂ := descend A (fun g => (P.ω (D.P.i g) : ℂ)) (fun a g => by
    rw [map_mul, map_mul, Units.val_mul, ← D.he a, P.hω (D.e a), Units.val_one, one_mul])
  have hφ : Continuous φ :=
    Continuous.quotient_lift (Z.isLocallyConstant_character.continuous.comp D.P.i.continuous) _
  have hm : Measurable (fun x : U.α → F => leftQuotientMap A (V.r x)) := by
    have h := V.levi.measurable.comp (measurable_id.prodMk (measurable_const (a := (1 : V.L))))
    simpa only [Function.comp_def, id, OneMemClass.coe_one, mul_one] using h
  exact hφ.measurable.comp hm

theorem regular [T2Space X] [IsTopologicalGroup (rationalPoints R.G)] : Z.Regular where
  measurable := Z.measurable_coeff
  bounded := ⟨1, fun x => (Z.unitary _).le⟩
  smooth := by
    have hk : Continuous fun p : U.Y × rationalPoints R.G => ((V.k p.1).val : G) :=
      continuous_subtype_val.comp (Z.continuous.comp continuous_fst)
    have hc : Continuous fun p : U.Y × rationalPoints R.G => B.conj (V.k p.1).val (Z.i p.2) :=
      (ParabolicChart.continuous_conj B D.P.ambient).comp
        (hk.prodMk (Z.isClosedEmbedding_i.continuous.comp continuous_snd))
    exact (Z.smooth.comp_continuous hc).mul (Z.isLocallyConstant_character.comp_continuous hk)
  compact := by
    have hK' : IsCompact
        ((fun q : G × X => B.conj q.1⁻¹ q.2) '' ((D.P.K : Set G) ×ˢ tsupport P.f)) :=
      (D.P.compact.prod Z.compact).image ((ParabolicChart.continuous_conj B D.P.ambient).comp
        (continuous_fst.inv.prodMk continuous_snd))
    refine HasCompactSupport.intro' (K := Set.univ ×ˢ (Z.i ⁻¹' _))
      (isCompact_univ.prod (Z.isClosedEmbedding_i.isCompact_preimage hK'))
      (isClosed_univ.prod (hK'.isClosed.preimage Z.isClosedEmbedding_i.continuous)) ?_
    rintro ⟨y, g⟩ hp
    have hf : P.f (B.conj (V.k y).val (Z.i g)) = 0 := by
      by_contra hne
      exact hp ⟨Set.mem_univ _, ((V.k y).val, B.conj (V.k y).val (Z.i g)),
        ⟨(V.k y).property, subset_tsupport _ hne⟩, ParabolicChart.conj_inv_conj B _ _⟩
    simp only [test, hf, zero_mul]

/-- The base point conjugated by the Levi embedding, on the Levi quotient. -/
def orbitPoint : LeftQuotient A → X :=
  descend A (fun g => B.conj (D.P.i g) Z.base) (fun a g => by
    have ha : D.P.i a.val ∈ H := D.he a ▸ (D.e a).property
    have hb : B.conj (D.P.i a.val) Z.base = Z.base := Z.fixed ha
    rw [map_mul, B.conj_mul, hb])

theorem continuous_orbitPoint : Continuous Z.orbitPoint :=
  Continuous.quotient_lift ((ParabolicChart.continuous_conj B D.P.ambient).comp
    (D.P.i.continuous.prodMk continuous_const)) _

/-- The point of the unshifted orbit, multiplied by the radical element, in
terms of the marginal coordinates. -/
def marginalPoint (q : LeftQuotient A × M × D.P.U) : X :=
  B.right (B.conj (D.P.i q.2.1⁻¹) (Z.orbitPoint q.1)) (D.P.i q.2.1 * q.2.2.val * (D.P.i q.2.1)⁻¹)

theorem continuous_marginalPoint : Continuous Z.marginalPoint := by
  have hl : Continuous fun q : LeftQuotient A × M × D.P.U => D.P.i q.2.1 :=
    D.P.i.continuous.comp (continuous_fst.comp continuous_snd)
  have hl' : Continuous fun q : LeftQuotient A × M × D.P.U => D.P.i q.2.1⁻¹ :=
    D.P.i.continuous.comp (continuous_fst.comp continuous_snd).inv
  exact D.P.ambient.continuous_right.comp
    (((ParabolicChart.continuous_conj B D.P.ambient).comp
      (hl'.prodMk (Z.continuous_orbitPoint.comp continuous_fst))).prodMk
      ((hl.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul hl.inv))

/-- On the unshifted orbit, a marginal in a compact rectangle forces the
unipotent and radical variables into a compact set. -/
theorem exists_bounds [IsTopologicalGroup (rationalPoints R.G)]
    {L₁ : Set (LeftQuotient A)} {L₂ : Set D.P.U} (h₁ : IsCompact L₁) (h₂ : IsCompact L₂) :
    ∃ (T₀ : Set (U.α → F)) (L₀ : Set (RationalPoint.unipotent R.χ)),
      IsCompact T₀ ∧ IsCompact L₀ ∧ ∀ y x n,
        B.conj (D.P.i (V.r x)) Z.base = B.right Z.origin (Z.j (U.ξ x).val) →
        V.marginal (y, x, n) ∈ L₁ ×ˢ L₂ → x ∈ T₀ ∧ n ∈ L₀ := by
  set C₂ := Z.marginalPoint '' (L₁ ×ˢ (V.L : Set M) ×ˢ L₂)
  have hC₂ : IsCompact C₂ := (h₁.prod (V.compact.prod h₂)).image Z.continuous_marginalPoint
  set K₀ := (fun p : (U.α → F) × RationalPoint.unipotent R.χ =>
    (U.ξ p.1 : rationalPoints R.G) * p.2.val) ⁻¹' (Z.i ⁻¹' C₂)
  have hK₀ : IsCompact K₀ :=
    U.closed.isCompact_preimage (Z.isClosedEmbedding_i.isCompact_preimage hC₂)
  refine ⟨Prod.fst '' K₀, Prod.snd '' K₀, hK₀.image continuous_fst, hK₀.image continuous_snd, ?_⟩
  intro y x n hx hmem
  obtain ⟨hm₁, hm₂⟩ := hmem
  have hK : (x, n) ∈ K₀ := by
    refine ⟨(leftQuotientMap A (V.r x * (V.l y).val), (V.l y).val,
      ⟨_, V.normalizes (V.l y) (V.s n)⟩), ⟨hm₁, (V.l y).property, hm₂⟩, ?_⟩
    change B.right (B.conj (D.P.i (V.l y).val⁻¹) (B.conj (D.P.i (V.r x * (V.l y).val)) Z.base))
      (D.P.i (V.l y).val * ((D.P.i (V.l y).val)⁻¹ * (V.s n).val * D.P.i (V.l y).val) *
        (D.P.i (V.l y).val)⁻¹) = Z.i ((U.ξ x : rationalPoints R.G) * n.val)
    rw [← B.conj_mul, ← map_mul, mul_inv_cancel_right, hx, Z.i_mul, Z.radical]
    congr 1
    group
  exact ⟨⟨_, hK, rfl⟩, ⟨_, hK, rfl⟩⟩

/-- The regularity, the box and the two sets of measure data. -/
theorem presentation [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space X]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [IsTopologicalGroup (rationalPoints R.G)]
    (hC : RaoChartStatement.{t,m}) (hQ : RaoQuotientStatement.{u,v,w,z,t,m,t}) :
    ∃ (h : Z.Regular) (W : (Z.chart h).Box) (T : W.data.Presentation P D.r.ν)
      (J : W.data.Reference D.marginal),
      T.j = Z.j ∧ T.i = Z.i ∧ T.r = (fun x => D.P.i (V.r x)) ∧
      T.k = (fun y => (V.k y).val) ∧ T.c = Z.c ∧ J.f = V.marginal ∧ IsCompact J.L := by
  have hreg := Z.regular
  -- a compact set of positive finite measure in the Levi quotient
  have : D.l.ν.Regular := D.l.compat.regular
  obtain ⟨L₁, -, hL₁, hL₁p⟩ := isOpen_univ.exists_lt_isCompact
    (Measure.measure_univ_pos.mpr D.l.compat.nonzero)
  have hL₁f : D.l.ν L₁ ≠ ∞ := hL₁.measure_lt_top.ne
  -- a compact neighbourhood of the identity in the radical
  have : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  obtain ⟨L₂, hL₂, hL₂1⟩ := exists_compact_mem_nhds (1 : D.P.U)
  have hL₂p : 0 < D.P.du L₂ := Measure.measure_pos_of_mem_nhds _ hL₂1
  have hL₂f : D.P.du L₂ ≠ ∞ := hL₂.measure_lt_top.ne
  have : SigmaFinite D.P.du := by
    have : SecondCountableTopology D.P.U :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    have : SigmaCompactSpace D.P.U := inferInstance
    infer_instance
  have : CompactSpace D.P.K := isCompact_iff_compactSpace.mp D.P.compact
  have hKp : 0 < D.P.dk Set.univ := isOpen_univ.measure_pos _ Set.univ_nonempty
  have hKf : D.P.dk Set.univ ≠ ∞ := measure_ne_top _ _
  obtain ⟨T₀, L₀, hT₀, hL₀, hkey⟩ := Z.exists_bounds hL₁ hL₂
  obtain ⟨W, hTW, hLW⟩ := hC (Z.chart hreg) T₀ L₀ hT₀ hL₀
  have : SigmaFinite U.ν := W.sν
  obtain ⟨-, -, hquot, hmarg⟩ := hQ V
  have hf : (fun p : U.Y × (U.α → F) × RationalPoint.unipotent R.χ =>
      leftQuotientMap H (D.P.i (V.r p.2.1) * Z.j p.2.2.val * (V.k p.1).val)) = V.quotient := by
    funext p
    simp only [LeviAverage.quotient, Z.radical]
  have hT : MeasurePreserving (fun p : U.Y × (U.α → F) × RationalPoint.unipotent R.χ =>
      leftQuotientMap H (D.P.i (V.r p.2.1) * Z.j p.2.2.val * (V.k p.1).val))
      (U.dy.prod (U.ν.prod U.du)) D.r.ν := by
    rw [hf]
    exact hquot
  let T : W.data.Presentation P D.r.ν :=
    { j := Z.j
      i := Z.i
      r := fun x => D.P.i (V.r x)
      k := fun y => (V.k y).val
      c := Z.c
      measure := hT
      intertwine := fun n g => Z.i_conj n.val g
      trivial := fun n => by
        rw [← Z.radical n]
        exact MonoidHom.mem_ker.mp (Z.trivial (V.s n).property)
      conjugate := by
        filter_upwards [Z.shift] with b hb
        refine ⟨hb.2, ?_⟩
        filter_upwards [Z.orbit, Z.commute b] with x hx hc
        refine ⟨?_, fun y g => ?_⟩
        · have hcm : (D.P.i (V.r x))⁻¹ * Z.j (R.a b).val =
              Z.j (R.a b).val * (D.P.i (V.r x))⁻¹ := hc.inv_left.eq
          calc B.conj (D.P.i (V.r x)) (P.p b)
              = B.left (Z.j (R.a b).val) (B.conj (D.P.i (V.r x)) Z.base) := by
                rw [hb.1, TwistedSpace.conj, TwistedSpace.conj, ← B.mul_left, hcm, B.mul_left,
                  B.commute]
            _ = Z.i (R.a b * U.ξ x : RationalPoint.levi R.χ) := by
                rw [hx, ← B.commute, Z.central, Subgroup.coe_mul, Z.i_mul]
                rfl
        · show (P.ω (D.P.i (V.r x)) : ℂ) * (P.f (B.conj (V.k y).val (Z.i g)) *
              (P.ω (V.k y).val : ℂ)) =
            P.f (B.conj (V.k y).val (Z.i g)) * (P.ω (D.P.i (V.r x) * (V.k y).val) : ℂ)
          rw [map_mul, Units.val_mul]
          ring }
  let J : W.data.Reference D.marginal :=
    { f := V.marginal
      measure := hmarg
      L := L₁ ×ˢ L₂
      measurable := by
        have := leftQuotient_t2Space A D.l.closed
        exact hL₁.isClosed.measurableSet.prod hL₂.isClosed.measurableSet
      positive := by
        simp only [ParabolicMeasures.marginal, Measure.smul_apply, smul_eq_mul,
          Measure.prod_prod]
        exact ENNReal.mul_pos hKp.ne' (ENNReal.mul_pos hL₁p.ne' hL₂p.ne').ne'
      finite := by
        simp only [ParabolicMeasures.marginal, Measure.smul_apply, smul_eq_mul,
          Measure.prod_prod]
        exact ENNReal.mul_ne_top hKf (ENNReal.mul_ne_top hL₁f hL₂f)
      inside := by
        have hae : ∀ᵐ p ∂(U.dy.prod (U.ν.prod U.du)),
            B.conj (D.P.i (V.r p.2.1)) Z.base = B.right Z.origin (Z.j (U.ξ p.2.1).val) :=
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae Z.orbit
        filter_upwards [hae] with p hp hmem
        obtain ⟨hx, hn⟩ := hkey p.1 p.2.1 p.2.2 hp hmem
        exact ⟨hTW hx, fun z hz => W.inside _ (hTW hx) z hz _ (hLW hn)⟩ }
  exact ⟨hreg, W, T, J, rfl, rfl, rfl, rfl, rfl, rfl, hL₁.prod hL₂⟩

end RaoModel

/-- The reduction of `RaoPresentationStatement` to the compact box of
`RaoChartStatement` and the pushforwards of `RaoQuotientStatement`. -/
theorem raoPresentation_of_chart_quotient (hC : RaoChartStatement.{t,m})
    (hQ : RaoQuotientStatement.{u,v,w,z,t,m,t}) : RaoPresentationStatement.{t,m,u,v,w,z} := by
  intro I _ F _ _ _ _ S R _ G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ B C A H D U P V Z
  exact Z.presentation hC hQ

/-- MW II.1.5: the common unipotent chart for the twisted test and the height
comparison. -/
theorem raoPresentation : RaoPresentationStatement.{t,m,u,v,w,z} :=
  raoPresentation_of_chart_quotient raoChartStatement raoQuotient.{u,v,w,z,t,m,t}

end Langlands.Endoscopy.Weighted.Unramified
