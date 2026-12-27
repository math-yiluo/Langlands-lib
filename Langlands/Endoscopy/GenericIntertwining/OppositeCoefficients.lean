import Langlands.Endoscopy.GenericIntertwining.UniformFunctional
import Langlands.Endoscopy.GenericIntertwining.OutwardWalls

/-! # Opposite products from two unnormalized local coefficients -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open CompactTesting
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}

namespace LeviParabolic

/-- The coefficients and the representation hypotheses can be checked
on independent sets. The opposite equations use the same two tests. -/
structure OppositeCoefficients (P Q : LeviParabolic M) (K : Subgroup G)
    (π : ℂ → Representation ℂ M V)
    (A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (B : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (P.toParabolic.ind (π z)))
    (c : ℂ → ℂ) where
  u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))
  v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))
  a : ℂ → ℂ
  b : ℂ → ℂ
  S : Set ℂ
  T : Set ℂ
  left : S ∈ 𝓝 (0 : ℂ)
  right : T ∈ 𝓝 (0 : ℂ)
  forward : P.CoefficientRelation Q K π A u v a S
  backward : Q.CoefficientRelation P K π B v u b T
  nonzero : ∃ f, u 0 f ≠ 0
  scalar : ∃ᶠ z in 𝓝[≠] (0 : ℂ), a z * b z * c z = 1
  generic : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (P.toParabolic.ind (π z)) ∧
    (P.toParabolic.ind (π z)).IsIrreducible ∧ (Q.toParabolic.ind (π z)).IsIrreducible

theorem OppositeCoefficients.products
    {A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {B : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (P.toParabolic.ind (π z))}
    {c : ℂ → ℂ} (d : P.OppositeCoefficients Q K π A B c)
    (X : P.FlatPicture K π) (Y : Q.FlatPicture K π) (hA : P.MeromorphicEntry Q K π A)
    (hB : Q.MeromorphicEntry P K π B) (hc : MeromorphicOn c Set.univ) :
    OnDense (fun z => (∀ f, B z (A z f) = c z • f) ∧ (∀ g, A z (B z g) = c z • g)) := by
  have h := d.forward.opposite d.backward hA hB X.extensions Y.extensions d.left d.right
    (hc 0 trivial) d.scalar
  obtain ⟨x, hx⟩ := d.nonzero
  obtain ⟨f, hf, rfl⟩ := X.extensions 0 x
  have hu := (d.forward.source 0 (mem_of_mem_nhds d.left) f hf).continuousAt.eventually_ne hx
  have hp : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      (∀ f, B z (A z f) = c z • f) ∧ (∀ g, A z (B z g) = c z • g) := by
    refine (d.generic.and_eventually (h.and (hu.filter_mono nhdsWithin_le_nhds))).mono ?_
    rintro z ⟨⟨ha, hi, hj⟩, hz, hn⟩
    exact compositions_of_coefficient (A z) (B z) ha hi hj hn (hz (f z))
  exact ((hB.comp hA).scalar_onDense X hc (s := 0) (hp.mono fun _ hz => hz.1)).and
    ((hA.comp hB).scalar_onDense Y hc (s := 0) (hp.mono fun _ hz => hz.2))

end LeviParabolic

namespace Lift.JacquetLine
variable [MeasurableSpace G] {D E : Parabolic G} {w : Lift D E}
    {τ : ℂ → Representation ℂ D.M V} (y : w.JacquetLine K τ)

/-- The target functional on the common-Levi picture, via the actual left translation. -/
def pulledTarget (z : ℂ) : Module.Dual ℂ (w.pullback.toParabolic.sections (τ z)) :=
  (y.Ωw z).val.comp (w.transports_pullback.conjugator.left (τ z)).toIntertwiningMap.toLinearMap

theorem pulledTarget_analytic (hw : w.rep ∈ K) (z : ℂ) (hz : z ∈ y.S) :
    w.pullback.AnalyticTestAt K τ y.pulledTarget z := by
  intro f hf
  let T (t : ℂ) := (w.transports_pullback.conjugator.left (τ t)).toIntertwiningMap.toLinearMap
  exact y.target.analytic (fun t => T t (f t))
    (fun t k hk => hf t 0 _ (K.mul_mem (K.inv_mem hw) hk)) z hz

/-- Both coefficient equations concern the unnormalized operators. Only
the forward one uses the Weyl presentation of its target. -/
def oppositeCoefficients (hw : w.rep ∈ K) (J : ∀ z, SameLeviFamily D.M (τ z))
    {a b c : ℂ → ℂ} (ha : MeromorphicOn a y.S) (hb : MeromorphicOn b y.S)
    (hf : ∀ f : ∀ z, D.sections (τ z), Flat D K τ f → ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s,
      a z * (y.Ωw z).val (w.normalizedOperator (τ z) (J z) 1 (f z)) = (y.Ω z).val (f z))
    (hg : ∀ g : ∀ z, w.pullback.toParabolic.sections (τ z), w.pullback.Flat K τ g →
      ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s,
        b z * (y.Ω z).val (J z w.pullback D.toLevi (g z)) = y.pulledTarget z (g z))
    (hn : ∃ f, (y.Ω 0).val f ≠ 0)
    (hs : ∃ᶠ z in 𝓝[≠] (0 : ℂ), a z * b z * c z = 1)
    (hi : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (D.ind (τ z)) ∧ (D.ind (τ z)).IsIrreducible ∧
      (w.pullback.toParabolic.ind (τ z)).IsIrreducible) :
    D.toLevi.OppositeCoefficients w.pullback K τ
      (fun z => J z D.toLevi w.pullback) (fun z => J z w.pullback D.toLevi) c := by
  have hu : ∀ t ∈ y.S, D.toLevi.AnalyticTestAt K τ (fun z => (y.Ω z).val) t :=
    fun t ht f h => y.source.analytic f (fun z k hk => h z 0 k hk) t ht
  refine ⟨fun z => (y.Ω z).val, y.pulledTarget, a, b, y.S, y.S,
    y.source.openSet.mem_nhds y.source.zero, y.target.openSet.mem_nhds y.target.zero,
    ⟨y.source.connected, hu, y.pulledTarget_analytic hw, ha, ?_⟩,
    ⟨y.target.connected, y.pulledTarget_analytic hw, hu, hb, hg⟩, hn, hs, hi⟩
  intro f h
  obtain ⟨s, hs', he⟩ := hf f (fun z k hk => h z 0 k hk)
  refine ⟨s, hs', he.mono fun z hz => ?_⟩
  let L := (w.transports_pullback.conjugator.left (τ z)).toIntertwiningMap.toLinearMap
  change a z * (y.Ωw z).val ((1 : ℂ) • L (J z D.toLevi w.pullback (f z))) = _ at hz
  rw [one_smul] at hz
  exact hz

end Lift.JacquetLine
end Langlands.Endoscopy.GenericIntertwining
