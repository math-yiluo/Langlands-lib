import Langlands.Shimura.Unitary.UnitaryChartStableTransport
import Langlands.BaseChange.Unitary.SimilitudeRelativeKernels
import Langlands.BaseChange.Unitary.SimilitudeRelativeTransports

/-! # Stable matching on multiplier-one charts -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2000

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.UnitaryFundamentalLemma Langlands.Hecke.TestFunction
open scoped NNReal

namespace Langlands.BaseChange.Unitary.RelativeProduct

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace scF scL haarF haarL

variable {I : Type*} [Fintype I] [DecidableEq I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)

/-- The product cyclic action restricted to multiplier one. -/
def kernelAction : Jₑ D →* Jₑ D :=
  ((action D).toMonoidHom.comp (Jₑ D).subtype).codRestrict (Jₑ D) fun x => by
    change νₑ D (action D x.val) = 1
    rw [νₑ_action, show νₑ D x.val = 1 from x.property, map_one]

private theorem unit_iff {P A : Type*} [Group P] [CommGroup A]
    (ν : P →* A) (K : Subgroup P) (x : P) :
    chartMultiplierProjection ν ⊥ x ∈ K.map (chartMultiplierProjection ν ⊥) ↔ ν x ∈ K.map ν := by
  rw [chartMultiplierProjection_mem_map_iff]
  simp only [Subgroup.mem_bot, inv_mul_eq_one, Subgroup.mem_map]

variable {D} {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (j : G ≃ₜ* J₀ D) (u : H ≃ₜ* Jₑ D) (z : G)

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

/-- The product Satake identity on ambient spherical extensions in tensor form. -/
def TensorIdentity (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)
    (f : SchwartzBruhat (P₀ D)) (φ : SchwartzBruhat (Pₑ D)) : Prop :=
  ∃ (m k : ℕ) (a : Fin m → ∀ i, biInvariant (D i).base.K.subgroup (D i).base.K.subgroup)
    (b : Fin k → ∀ i, biInvariant (D i).upper.K.subgroup (D i).upper.K.subgroup),
    f = (∑ j, SchwartzBruhat.piTensor fun i => (a j i).val) ∧
    φ = (∑ j, SchwartzBruhat.piTensor fun i => (b j i).val) ∧
    ∀ χ : ∀ i, (D i).base.UnramifiedCharacter,
      (∑ j, ∏ i, (D i).base.satakeTransform (a j i).val (χ i).val) =
        ∑ j, ∏ i, (D i).upper.satakeTransform (b j i).val ((χ i).val.comp (D i).torusNorm)

variable {θ : H →* H} {X : Set G} {Y : Set H}
  {μ : Measure G} {η : Measure H} [μ.IsHaarMeasure] [η.IsHaarMeasure]
  [μ.IsMulRightInvariant] [η.IsMulRightInvariant]

/-- Descent of the stable identity for matching tensor sums to the two kernels. -/
theorem kernel_matching (core : ∀ i f φ, IsNormPair (D i) f φ → RegularStableMatching (D i) f φ)
    (hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i))
    (hu : ∀ y, u (θ y) = kernelAction D (u y))
    (hX : ∀ x, x ∈ X ↔ (j x).val ∈ ordinaryFibre D γ)
    (hY : ∀ y, y ∈ Y ↔ (u y).val ∈ twistedFibre D γ)
    (hμ : μ.map j ((K₀ D).subgroupOf (J₀ D)).carrier = 1)
    (hη : η.map u ((Kₑ D).subgroupOf (Jₑ D)).carrier = 1)
    (s : ConjugacyRepresentatives idG X) (v : ConjugacyRepresentatives θ Y)
    (o : RegularOrbitalMeasures idG μ X) (p : RegularOrbitalMeasures θ η Y)
    (m : Measure T) [m.IsHaarMeasure]
    (ho : ∀ k, OrdinaryTransport j z m (s.rep k).val (o.centralizer (s.rep k)))
    (hp : ∀ k, TwistedTransport j u z θ m (v.rep k).val (p.centralizer (v.rep k)))
    {f : SchwartzBruhat (J₀ D)} {φ : SchwartzBruhat (Jₑ D)}
    {a : SchwartzBruhat (P₀ D)} {b : SchwartzBruhat (Pₑ D)}
    (hf : IsChartSphericalExtension (J₀ D) (K₀ D) f a)
    (hφ : IsChartSphericalExtension (Jₑ D) (Kₑ D) φ b) (hs : TensorIdentity D a b) :
    (∀ k, Integrable (twistedOrbitFunction idG (s.rep k).val (f ∘ j)) (o.quotient (s.rep k))) ∧
    (∀ k, Integrable (twistedOrbitFunction θ (v.rep k).val (φ ∘ u)) (p.quotient (v.rep k))) ∧
    s.signedOrbitalIntegral o (fun _ => 1) (f ∘ j) = v.signedOrbitalIntegral p (fun _ => 1) (φ ∘ u) := by
  let : ∀ i, LocallyCompactSpace ((D i).base.centralizer (γ i)) := fun i =>
    ((D i).base.isClosed_centralizer (γ i)).locallyCompactSpace
  let q (i : I) : Measure ((D i).base.centralizer (γ i)) := Measure.haar
  have : ∀ i, (q i).IsHaarMeasure := fun i => by unfold q; infer_instance
  have hν : ν₀ D γ = 1 := (j z).property
  choose r hr using fun i => (D i).exists_stableFamilies_multiplier (hγ i) (q i) 1
    (Subgroup.one_mem _) ((map_one (D i).scalarNorm).trans (congrFun hν i).symm)
  have hself : γ ∈ ordinaryFibre D γ := fun _ => ⟨rfl, 1, by rw [map_one, MulAut.one_apply]⟩
  obtain ⟨M, -⟩ := (disintegration₀ D hγ (j z) hself).2 _ _ inferInstance (volume_K₀ D)
    (reference_haar (μ := q))
  let c := chartReferenceEquiv j z
  obtain ⟨d,hd,hscale⟩ := exists_intersection_scale M continuous_id (isClosed_J₀ D) c m
  have hc : Measurable (fun t => (c t).val) := (continuous_subtype_val.comp c.continuous).measurable
  have h₀ := stable_chart_transport M hd _ hc hscale (ordinary r) (transportF r)
    (transportF_preserving r) (isOpen_map_ν₀_K₀ D) (isOpen_map_ν₀_K₀ D)
    (fun y t => by rw [transportF_multiplier])
    (fun y t => by rw [unit_iff, unit_iff, transportF_multiplier])
    (σ := MonoidHom.id _) j (fun _ => rfl) hX s o (isClosed_J₀ D) (fun _ => rfl)
    continuous_id continuous_id hμ (volume_K₀ D)
    (fun _ h g i => (D i).base.isStablyConjugate_conj (h i) (g i))
    (fun i => (ordinary_multiplier ((ordinary r).reps.rep i)).trans hν) (disintegration₀ D hγ)
  have hₑ := stable_chart_transport M hd _ hc hscale (twisted r) (transportL r)
    (transportL_preserving r) (isOpen_map_ν₀_K₀ D) (isOpen_map_νₑ_Kₑ D)
    (fun y t => by
      have he : νₑ D (transportL r y t).val = extendScalars D (ν₀ D t.val) := rfl
      rw [he, Subgroup.mem_bot, Subgroup.mem_bot, ← map_one (extendScalars D)]
      exact (extendScalars_injective D).eq_iff)
    (fun y t => by
      rw [unit_iff, unit_iff]
      exact extendScalars_mem_map_Kₑ_iff D _)
    u hu hY v p (isClosed_Jₑ D) (fun _ => rfl)
    (((continuous_action D).comp continuous_subtype_val).subtype_mk _) (continuous_action D)
    hη (volume_Kₑ D) (fun _ h g i => (D i).isNormOf_twistedConj (h i) (g i))
    (fun k => twisted_multiplier r 1 hr k) (disintegrationₑ D hγ)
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
  obtain ⟨_, _, a', b', rfl, rfl, hsat⟩ := hs
  exact ⟨H₀.1, Hₑ.1, H₀.2.trans ((congrArg (d • ·) (matching r core a' b' hsat)).trans Hₑ.2.symm)⟩

end Langlands.BaseChange.Unitary.RelativeProduct
