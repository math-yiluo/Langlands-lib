import Langlands.BaseChange.Unitary.SimilitudeChartAmbientSupport
import Langlands.Shimura.Unitary.UnitaryKernelStableMatching

/-! # Descent of ambient stable matching to a multiplier chart -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2000

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.UnitaryFundamentalLemma Langlands.Hecke.TestFunction
open scoped NNReal

namespace Langlands.BaseChange.Unitary.SimilitudeChartDatum
open RelativeProduct
attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace scF scL haarF haarL

private theorem from_borel {P A : Type*} [Group P] [CommGroup A] [TopologicalSpace P]
    [IsTopologicalGroup P] [TopologicalSpace A] [IsTopologicalGroup A]
    [m : MeasurableSpace P] [BorelSpace P] {ν : P →* A} {C : Subgroup A} {K : Subgroup P}
    {τ : P →* P} {x : C.comap ν}
    (h : letI : MeasurableSpace P := borel P
         letI : BorelSpace P := ⟨rfl⟩
         HasChartOrbitalDisintegration ν C K τ x) : HasChartOrbitalDisintegration ν C K τ x := by
  have he : m = borel P := BorelSpace.measurable_eq
  subst m
  exact h
variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (R : SimilitudeChartDatum (F₀ := F₀) F n)
  (ρ : ChartMultiplierConstraint)
  [Fintype I] [Nonempty I] [DecidableEq I]

local notation "D" => SimilitudeChartDatum.relative R

/-- Equality in the ambient products at every regular reference point of the chart. -/
def AmbientMatching (a : SchwartzBruhat R.P₀) (b : SchwartzBruhat R.Pₑ) : Prop :=
  ∀ (z : R.J₀ ρ) (hz : R.IsRegular z.val)
    (q : ∀ i, Measure ((D i).base.centralizer (z.val i))) [∀ i, (q i).IsHaarMeasure]
    (r : ∀ i, (D i).StableFamilies (hz i) (q i)),
    (ordinary r).stableLinear a = (twisted r).stableLinear b

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (j : G ≃ₜ* R.J₀ ρ) (u : H ≃ₜ* R.Jₑ ρ) (z : G)

local notation "idG" => MonoidHom.id G
local notation "γ" => Subtype.val (j z)
local notation "T" => twistedCentralizer (MonoidHom.id G) z

/-- Transport through arbitrary local ordinary conjugators in the matrix groups. -/
def OrdinaryTransport (m : Measure T) (x : G) (a : Measure (twistedCentralizer idG x)) : Prop :=
  ∀ h : ∀ i, (D i).base.H,
    (∀ i, MulAut.conj (h i) ((D i).base.matrixUnit (γ i)) = (D i).base.matrixUnit ((j x).val i)) →
    ∃ l : T → twistedCentralizer idG x, Measurable l ∧ a = m.map l ∧
      ∀ t i, (D i).base.matrixUnit ((j (l t).val).val i) =
        MulAut.conj (h i) ((D i).base.matrixUnit ((j t.val).val i))

/-- Transport through arbitrary local conjugators to the norm, after scalar extension. -/
def TwistedTransport (θ : H →* H) (m : Measure T) (x : H)
    (a : Measure (twistedCentralizer θ x)) : Prop :=
  ∀ h : ∀ i, (D i).upper.H,
    (∀ i, MulAut.conj (h i) ((D i).upper.matrixUnit ((D i).baseChange (γ i))) =
      (D i).upper.matrixUnit ((D i).norm ((u x).val i))) →
    ∃ l : T → twistedCentralizer θ x, Measurable l ∧ a = m.map l ∧
      ∀ t i, (D i).upper.matrixUnit ((u (l t).val).val i) =
        MulAut.conj (h i) ((D i).ambientExtend ((D i).base.matrixUnit ((j t.val).val i)))

variable {θ : H →* H} {X : Set G} {Y : Set H}
  {μ : Measure G} {η : Measure H} [μ.IsHaarMeasure] [η.IsHaarMeasure]
  [μ.IsMulRightInvariant] [η.IsMulRightInvariant]

/-- A single reference measure and the two conjugation formulas suffice to descend
an ambient identity to the chart, including fibres without a scalar norm. -/
theorem chart_matching
    (hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i))
    (hu : ∀ y, u (θ y) = R.chartTwist ρ (u y))
    (hX : ∀ x, x ∈ X ↔ (j x).val ∈ RelativeProduct.ordinaryFibre D γ)
    (hY : ∀ y, y ∈ Y ↔ (u y).val ∈ twistedFibre D γ)
    (hμ : μ.map j ((R.K₀).subgroupOf (R.J₀ ρ)).carrier = 1)
    (hη : η.map u ((R.Kₑ).subgroupOf (R.Jₑ ρ)).carrier = 1)
    (s : ConjugacyRepresentatives idG X) (v : ConjugacyRepresentatives θ Y)
    (o : RegularOrbitalMeasures idG μ X) (p : RegularOrbitalMeasures θ η Y)
    (m : Measure T) [m.IsHaarMeasure]
    (ho : ∀ k, OrdinaryTransport R ρ j z m (s.rep k).val (o.centralizer (s.rep k)))
    (hp : ∀ k, TwistedTransport R ρ j u z θ m (v.rep k).val (p.centralizer (v.rep k)))
    {f : SchwartzBruhat (R.J₀ ρ)} {φ : SchwartzBruhat (R.Jₑ ρ)}
    {a : SchwartzBruhat (R.P₀)} {b : SchwartzBruhat (R.Pₑ)}
    (hf : IsChartSphericalExtension (R.J₀ ρ) (R.K₀) f a)
    (hφ : IsChartSphericalExtension (R.Jₑ ρ) (R.Kₑ) φ b) (hs : R.AmbientMatching ρ a b) :
    (∀ k, Integrable (twistedOrbitFunction idG (s.rep k).val (f ∘ j)) (o.quotient (s.rep k))) ∧
    (∀ k, Integrable (twistedOrbitFunction θ (v.rep k).val (φ ∘ u)) (p.quotient (v.rep k))) ∧
    s.signedOrbitalIntegral o (fun _ => 1) (f ∘ j) = v.signedOrbitalIntegral p (fun _ => 1) (φ ∘ u) := by
  let : ∀ i, LocallyCompactSpace ((D i).base.centralizer (γ i)) := fun i =>
    ((D i).base.isClosed_centralizer (γ i)).locallyCompactSpace
  let q (i : I) : Measure ((D i).base.centralizer (γ i)) := Measure.haar
  have : ∀ i, (q i).IsHaarMeasure := fun i => by unfold q; infer_instance
  obtain ⟨fam⟩ := R.nonempty_chartFamilies ρ (j z) hγ q
  let r := fam.localFamilies
  have hd₀ (x : R.J₀ ρ) (hx : x.val ∈ RelativeProduct.ordinaryFibre D γ) :
      HasChartOrbitalDisintegration R.ν₀ (R.C₀ ρ) R.K₀ (MonoidHom.id R.P₀) x :=
    from_borel (((chartQuotientMeasureComparison R ρ).2.2 (j z) hγ).1 x hx).2
  have hdₑ (x : R.Jₑ ρ) (hx : x.val ∈ twistedFibre D γ) :
      HasChartOrbitalDisintegration R.νₑ (R.Cₑ ρ) R.Kₑ R.action.toMonoidHom x :=
    from_borel (((chartQuotientMeasureComparison R ρ).2.2 (j z) hγ).2 x hx).2.1
  have hself : γ ∈ RelativeProduct.ordinaryFibre D γ := fun _ => ⟨rfl, 1, by rw [map_one, MulAut.one_apply]⟩
  obtain ⟨M, -⟩ := (hd₀ (j z) hself).2 _ _ inferInstance (volume_K₀ D)
    (reference_haar (μ := q))
  let c := chartReferenceEquiv j z
  obtain ⟨d,hd,hscale⟩ := exists_intersection_scale M continuous_id (R.isClosed_J₀ ρ) c m
  have hc : Measurable (fun t => (c t).val) := (continuous_subtype_val.comp c.continuous).measurable
  have hrep (i) : ((ordinary r).reps.rep i).val ∈ R.J₀ ρ := by
    change RelativeProduct.ν₀ D _ ∈ R.C₀ ρ
    rw [ordinary_multiplier ((ordinary r).reps.rep i)]
    exact (j z).property
  have h₀ := stable_chart_transport M hd _ hc hscale (ordinary r) (transportF r)
    (transportF_preserving r) R.isOpen_map_ν₀_K₀ R.isOpen_map_ν₀_K₀
    (fun y t => by
      have h : R.ν₀ (transportF r y t).val = R.ν₀ t.val := transportF_multiplier r y t
      rw [h])
    (fun y t => by
      have h : R.ν₀ (transportF r y t).val = R.ν₀ t.val := transportF_multiplier r y t
      rw [chartMultiplierProjection_mem_map_iff, chartMultiplierProjection_mem_map_iff, h])
    (σ := MonoidHom.id _) j (fun _ => rfl) hX s o (R.isClosed_J₀ ρ) (fun _ => rfl)
    continuous_id continuous_id hμ (volume_K₀ D)
    (fun _ h g i => (D i).base.isStablyConjugate_conj (h i) (g i))
    hrep hd₀
  have H₀ : (∀ k, Integrable (twistedOrbitFunction idG (s.rep k).val (f ∘ j)) (o.quotient (s.rep k))) ∧
      s.signedOrbitalIntegral o (fun _ => 1) (f ∘ j) = d • (ordinary r).stableLinear a := by
    refine h₀ ?_ hf
    intro i g k hg
    let y := (ordinary r).reps.rep i
    let h l := ((D l).base.matrixUnit (g l))⁻¹ * ((r l).hF ⟨y.val l, y.property l⟩).val
    have hh l : MulAut.conj (h l) ((D l).base.matrixUnit (γ l)) =
        (D l).base.matrixUnit ((j (s.rep k).val).val l) := by
      have he : (g l)⁻¹ * y.val l * g l = (j (s.rep k).val).val l := congrFun hg l
      unfold h
      rw [map_mul, MulAut.mul_apply, ((r l).hF ⟨y.val l, y.property l⟩).property,
        MulAut.conj_apply, inv_inv, ← he, map_mul, map_mul, map_inv]
    obtain ⟨w, hw, hw', hw''⟩ := ho k h hh
    refine ⟨w, hw, hw', fun t => funext fun l => (D l).base.matrixUnit_injective ?_⟩
    refine (hw'' t l).trans ?_
    conv_lhs => unfold h; rw [map_mul, MulAut.mul_apply, MulAut.conj_apply, inv_inv]
    conv_rhs => simp only [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, transportF_matrix]
    rfl
  have heq := hs (j z) hγ q r
  refine ⟨H₀.1, ?_⟩
  by_cases hn : R.ScalarNormCondition ρ (j z)
  case neg =>
    have he (k : Fin v.count) : False := hn
      (((chartNormFibreComparison R ρ).2.2.2 (j z) hγ).1.mp
        ⟨u (v.rep k).val, (hY _).mp (v.rep k).property⟩).1
    refine ⟨fun k => (he k).elim, H₀.2.trans ?_⟩
    rw [heq, R.twisted_sum_zero ρ hn r hφ, smul_zero]
    exact (Finset.sum_eq_zero fun k _ => (he k).elim).symm
  have hₑ := stable_chart_transport M hd _ hc hscale (twisted r) (transportL r)
    (transportL_preserving r) R.isOpen_map_ν₀_K₀ R.isOpen_map_νₑ_Kₑ
    (fun y t => R.extendScalars_mem_Cₑ_iff ρ _)
    (fun y t => by
      rw [chartMultiplierProjection_mem_map_iff, chartMultiplierProjection_mem_map_iff]
      exact R.exists_Kₑ_extendScalars_iff ρ _)
    u hu hY v p (R.isClosed_Jₑ ρ) (fun _ => rfl)
    (((continuous_action D).comp continuous_subtype_val).subtype_mk _) (continuous_action D)
    hη (volume_Kₑ D) (fun _ h g i => (D i).isNormOf_twistedConj (h i) (g i))
    (fam.inChart hn) hdₑ
  have Hₑ : (∀ k, Integrable (twistedOrbitFunction θ (v.rep k).val (φ ∘ u)) (p.quotient (v.rep k))) ∧
      v.signedOrbitalIntegral p (fun _ => 1) (φ ∘ u) = d • (twisted r).stableLinear b := by
    refine hₑ ?_ hφ
    intro i g k hg
    let y := (twisted r).reps.rep i
    let h l := ((D l).upper.matrixUnit (g l))⁻¹ * ((r l).hL ⟨y.val l, y.property l⟩).val
    have hh l : MulAut.conj (h l) ((D l).upper.matrixUnit ((D l).baseChange (γ l))) =
        (D l).upper.matrixUnit ((D l).norm ((u (v.rep k).val).val l)) := by
      have he : twistedConj (D l).action (g l) (y.val l) = (u (v.rep k).val).val l := congrFun hg l
      unfold h
      rw [map_mul, MulAut.mul_apply, ((r l).hL ⟨y.val l, y.property l⟩).property, ← he, twistedConj_apply]
      unfold UnramifiedSimilitudeDatum.norm
      rw [orderedNorm_twistedConj, (D l).action_period, MulAut.one_apply, MulAut.conj_apply,
        map_mul, map_mul, map_inv, inv_inv]
    obtain ⟨w, hw, hw', hw''⟩ := hp k h hh
    refine ⟨w, hw, hw', fun t => funext fun l => (D l).upper.matrixUnit_injective ?_⟩
    refine (hw'' t l).trans ?_
    conv_lhs => unfold h; rw [map_mul, MulAut.mul_apply, MulAut.conj_apply, inv_inv]
    conv_rhs => simp only [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, transportL_matrix]
    rfl
  exact ⟨Hₑ.1, H₀.2.trans ((congrArg (d • ·) heq).trans Hₑ.2.symm)⟩

end Langlands.BaseChange.Unitary.SimilitudeChartDatum
