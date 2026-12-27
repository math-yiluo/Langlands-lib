import Langlands.Endoscopy.GenericIntertwining.SingleFlatTest
import Langlands.Endoscopy.GenericIntertwining.GammaPath

/-! # Specialization from a single Jacquet comparison -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open Whittaker Langlands.LocalFactor.CommonClosure InversionProduct SignedPermutation ClassicalTable

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G} {D P : Parabolic G}
    {π : ℂ → Representation ℂ D.M V} {w : Lift D P} {C : ℂ → ℂ}

namespace Lift.JacquetLine

/-- Only one family of sections is tested against the proposed scalar. -/
structure Probe (y : w.JacquetLine K π)
    (A : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z)))) (C : ℂ → ℂ) where
  dimension : Module.finrank ℂ (functionals y.U y.ρ (D.ind (π 0))) = 1
  f : ∀ z, D.sections (π z)
  flat : Flat D K π f
  nonzero : (y.Ω 0).val (f 0) ≠ 0
  compare : ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s, C z * (y.Ωw z).val (A z (f z)) = (y.Ω z).val (f z)

variable {y : w.JacquetLine K π} {J : ∀ z, SameLeviFamily D.M (π z)}
    (a : y.Probe (fun z => w.normalizedOperator (π z) (J z) 1) C)

def Probe.toSingle (hw : w.rep ∈ K) (hc : MeromorphicOn C y.S) :
    D.toLevi.SingleFlatTest w.pullback K π (fun z => J z D.toLevi w.pullback)
      (fun z => (y.Ω z).val) y.pulledTarget C y.S where
  zero := y.source.zero
  connected := y.source.connected
  source z hz f hf := y.source.analytic f (fun t _ hk => hf t 0 _ hk) z hz
  target := y.pulledTarget_analytic hw
  scalar := hc
  U := y.U
  χ := y.ρ
  initial := (y.Ω 0).property
  dimension := a.dimension
  equivariant := (Eventually.of_forall fun z =>
    ⟨(y.Ω z).property, (functionalsComap
      (w.transports_pullback.conjugator.left (π z)).toIntertwiningMap (y.Ωw z)).property⟩).frequently
  sectionAt := a.f
  flat z t k hk := (a.flat z k hk).trans (a.flat t k hk).symm
  nonzero := a.nonzero
  compare := by
    obtain ⟨s, hs, h⟩ := a.compare
    refine ⟨s, hs, h.mono fun z hz => ?_⟩
    change C z * (y.Ωw z).val ((1 : ℂ) • w.transports_pullback.conjugator.left (π z)
      (J z D.toLevi w.pullback (a.f z))) = _ at hz
    rw [one_smul] at hz
    exact hz

include a in
theorem Probe.uniform (hw : w.rep ∈ K) (hc : MeromorphicOn C y.S)
    {X : D.toLevi.FlatPicture K π} (hr : X.RegularAction)
    (hm : D.toLevi.MeromorphicEntry w.pullback K π (fun z => J z D.toLevi w.pullback)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, C z * (y.Ωw z).val
      (w.normalizedOperator (π z) (J z) 1 f) = (y.Ω z).val f := by
  filter_upwards [(a.toSingle hw hc).uniform hm hr
    (y.source.openSet.mem_nhds y.source.zero)] with z hz
  intro f
  change C z * (y.Ωw z).val ((1 : ℂ) • w.transports_pullback.conjugator.left (π z)
    (J z D.toLevi w.pullback f)) = _
  rw [one_smul]
  exact hz f

end Lift.JacquetLine

namespace Conjugator

variable (ε : Conjugator D P) (w₀ : Lift D D)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (π z)))

omit [MeasurableSpace G] in
private theorem symm_eval (ρ : Representation ℂ D.M V) (f : P.sections (ε.toLift.act ρ)) (g : G) :
    D.eval ρ ((ε.left ρ).symm f) g = P.eval (ε.toLift.act ρ) f (ε.rep * g) := by
  have h := ε.left_eval ρ ((ε.left ρ).symm f) (ε.rep * g)
  rw [Representation.Equiv.apply_symm_apply, inv_mul_cancel_left] at h
  exact h.symm

private def pullLine (ρ : Representation ℂ D.M V) (U : Subgroup G) (χ : U →* ℂˣ) :
    functionals U χ (P.ind (ε.toLift.act ρ)) ≃ₗ[ℂ] functionals U χ (D.ind ρ) :=
  LinearEquiv.ofLinearMap (functionalsComap (ε.left ρ).toIntertwiningMap)
    (functionalsComap (ε.left ρ).symm.toIntertwiningMap)
    (by
      ext L f
      change L.val ((ε.left ρ).symm (ε.left ρ f)) = L.val f
      rw [Representation.Equiv.symm_apply_apply])
    (by
      ext L f
      change L.val (ε.left ρ ((ε.left ρ).symm f)) = L.val f
      rw [Representation.Equiv.apply_symm_apply])

/-- Transport the one test from the residual source. The two operators
are related by exact inverse translation at each parameter. -/
def probeBack (hε : ε.rep ∈ K) (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {A : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (w₀.act (π z)))}
    (a : y.Probe (fun z => ε.untranslate w₀ (π z) (A z)) C) :
    (ε.jacquetBack w₀ y hε hi).Probe A C where
  dimension := (ε.pullLine (π 0) y.U y.ρ).finrank_eq.symm.trans a.dimension
  f z := (ε.left (π z)).symm (a.f z)
  flat z k hk := by
    rw [ε.symm_eval, ε.symm_eval]
    exact a.flat z _ (K.mul_mem hε hk)
  nonzero := by
    change (y.Ω 0).val (ε.left (π 0) ((ε.left (π 0)).symm (a.f 0))) ≠ 0
    rw [Representation.Equiv.apply_symm_apply]
    exact a.nonzero
  compare := by
    obtain ⟨s, hs, h⟩ := a.compare
    refine ⟨s, hs, h.mono fun z hz => ?_⟩
    let f := (ε.left (π z)).symm (a.f z)
    have ht := ε.target_translate w₀ (π z) (y.Ωw z) (ε.untranslate w₀ (π z) (A z)) f
    rw [ε.translate_untranslate w₀ (π z) (A z)] at ht
    change C z * (ε.target w₀ (π z) (y.Ωw z)).val (A z f) = (y.Ω z).val (ε.left (π z) f)
    rw [ht, show ε.left (π z) f = a.f z from (ε.left (π z)).apply_symm_apply _]
    exact hz

end Conjugator

namespace PairAssembly.WeylWeights.ReflectedLine

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)} {σ : SignedPermutation m}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {π₀ : Representation ℂ D.M V}
    {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

theorem ordinary_of_probe (b : W.ReflectedLine K π₀ A q T B)
    (y : w.JacquetLine K (W.twists π₀ A q)) (hw : w.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (a : y.Probe (fun z => w.normalizedOperator (W.twists π₀ A q z) (T z) 1)
      (fun z => (x.factors.table.coefficients d l z).prod)) :
    w.WhittakerEquation (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨hp, ht⟩ := framed_membership w W.source W.target
  have hr := (b.height _ hp).regular π₀ q W.twist (fun _ => analyticAt_const.mul analyticAt_id)
  refine b.ordinary y hw h hl he y.source.zero (a.uniform hw ?_ hr
    (b.meromorphic _ hp _ ht)).frequently
  rw [← x.factors.table.coefficient_eq]
  exact (x.factors.table.product d l).coefficient_meromorphic y.S

theorem exceptional_of_probe {D' : Parabolic G} {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (b : W.ReflectedLine K π₀ A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π₀ A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (a : y.Probe (fun z => ε.untranslate w₀ (W.twists π₀ A q z)
      (w₀.normalizedOperator (W.twists π₀ A q z) (T z) 1))
      (fun z => (x.factors.table.coefficients d l z).prod)) :
    w₀.ExceptionalEquation ε (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π₀ A q 0) (y.Ωw 0)) := by
  have hp := (framed_membership w₀ W.source W.target).1
  have hi := ((b.height _ hp).picture π₀ q W.twist).iwasawa
  exact ε.jacquetBack_equation w₀ y hε hi _
    (b.ordinary_of_probe (ε.jacquetBack w₀ y hε hi) hw h hl he (ε.probeBack w₀ y hε hi a))

end PairAssembly.WeylWeights.ReflectedLine
end Langlands.Endoscopy.GenericIntertwining
