import Langlands.Endoscopy.GenericIntertwining.WhittakerGerm
import Langlands.Endoscopy.GenericIntertwining.UniformFunctional

/-! # Aligning Whittaker tests by one central value -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ M V}
    {u u' : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))}
    {v v' : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {X : P.FlatPicture K π} {Y : Q.FlatPicture K π}

/-- Two tests may literally coincide. Otherwise we compare them on
one vector at zero, assuming multiplicity one there and simultaneous
equivariance on an accumulating set. -/
inductive TestAlignment (P : LeviParabolic M) (K : Subgroup G) (π : ℂ → Representation ℂ M V)
    (u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))) :
    (∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))) → Prop where
  | same : TestAlignment P K π u u
  | probe (u' : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z)))
      (ha : ∀ᶠ z in 𝓝 (0 : ℂ), P.AnalyticTestAt K π u' z)
      (U : Subgroup G) (χ : U →* ℂˣ)
      (hd : Module.finrank ℂ (Whittaker.functionals U χ (P.toParabolic.ind (π 0))) = 1)
      (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
        u z ∈ Whittaker.functionals U χ (P.toParabolic.ind (π z)) ∧
        u' z ∈ Whittaker.functionals U χ (P.toParabolic.ind (π z)))
      (x : P.toParabolic.sections (π 0)) (hn : u 0 x ≠ 0) (hx : u 0 x = u' 0 x) :
      TestAlignment P K π u u'

/-- The proportionality factor works simultaneously on every vector,
even if the common equivariance was only tested intermittently. -/
theorem TestAlignment.ratio (h : P.TestAlignment K π u u') (hr : X.RegularAction)
    (hu : ∀ᶠ z in 𝓝 (0 : ℂ), P.AnalyticTestAt K π u z) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f, u' z f = r z * u z f := by
  cases h with
  | same => exact ⟨fun _ => 1, analyticAt_const, rfl, Eventually.of_forall fun _ _ => (one_mul _).symm⟩
  | probe u' ha U χ hd he x hn hx =>
    let L := fun z => (u z).comp (X.fiber z).toLinearMap
    let T := fun z => (u' z).comp (X.fiber z).toLinearMap
    have hL (f) : AnalyticAt ℂ (fun z => L z f) 0 := hu.self_of_nhds _ (X.flat f)
    have hT (f) : AnalyticAt ℂ (fun z => T z f) 0 := ha.self_of_nhds _ (X.flat f)
    have h₁ : L 0 x = u 0 x := congrArg (u 0) (X.fiber_at_zero x)
    have h₂ : T 0 x = u' 0 x := congrArg (u' 0) (X.fiber_at_zero x)
    have hn' : L 0 x ≠ 0 := h₁ ▸ hn
    let A := X.subgroup hr U
    have hχ : L 0 ∈ Whittaker.functionals U χ (P.toParabolic.ind (π 0)) :=
      A.specializes hL (he.mono fun z hz => X.pull_equivariant hz.1)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp (hu.and ha)
    have hb : (0 : ℂ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
    have hp {z : ℂ} (hz : z ∈ Metric.ball 0 δ) :=
      A.proportional (L := L) (T := T) ⟨_, hχ⟩ hd hn'
      (convex_ball (0 : ℂ) δ).isPreconnected hb
      (fun f z hz => (hδ' hz).1 _ (X.flat f)) (fun f z hz => (hδ' hz).2 _ (X.flat f))
      (he.mono fun z ht g f => ⟨X.pull_equivariant ht.1 g f, X.pull_equivariant ht.2 g f⟩) hz
    refine ⟨fun z => T z x / L z x, (hT x).div (hL x) hn', ?_, ?_⟩
    · simp only [h₂, ← hx, h₁, div_self hn]
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ, (hL x).continuousAt.eventually_ne hn']
        with z hz hne
      intro f
      obtain ⟨g, rfl⟩ := (X.fiber z).surjective f
      change T z g = T z x / L z x * L z g
      rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
      exact hp hz g

/-- A coefficient comparison near zero with a holomorphic scalar
correction equal to one at zero. -/
def UpToUnit (P Q : LeviParabolic M) (π : ℂ → Representation ℂ M V)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z)))
    (v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))) (c : ℂ → ℂ) : Prop :=
  ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = 1 ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, r z * (c z * v z (J z f)) = u z f

variable {J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {c : ℂ → ℂ} {S : Set ℂ}

/-- Changing both tests multiplies the coefficient by the quotient
of the source and target changes. No division by the coefficient occurs. -/
theorem CoefficientRelation.align (h : P.CoefficientRelation Q K π J u v c S)
    (hs : S ∈ 𝓝 (0 : ℂ)) (hm : P.MeromorphicEntry Q K π J)
    (hr : X.RegularAction) (hr' : Y.RegularAction)
    (hu : P.TestAlignment K π u u') (hv : Q.TestAlignment K π v v') :
    P.UpToUnit Q π J u' v' c := by
  obtain ⟨a, ha, ha₀, h₁⟩ := hu.ratio hr (Eventually.mono hs h.source)
  obtain ⟨b, hb, hb₀, h₂⟩ := hv.ratio hr' (Eventually.mono hs h.target)
  have hne : b 0 ≠ 0 := by rw [hb₀]; exact one_ne_zero
  refine ⟨fun z => a z / b z, ha.div hb hne, by simp only [ha₀, hb₀, div_one], ?_⟩
  filter_upwards [h.uniform hm X.extensions hs, h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds, (hb.continuousAt.eventually_ne hne).filter_mono
      nhdsWithin_le_nhds] with z hz h₁z h₂z hn
  intro f
  rw [h₁z, h₂z, mul_left_comm (c z), hz, ← mul_assoc, div_mul_cancel₀ _ hn]

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
