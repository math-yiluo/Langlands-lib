import Langlands.BaseChange.Unitary.SimilitudeFibreProductSummation
import Langlands.BaseChange.Unitary.SimilitudeNormFibreExistenceProof
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.TraceFormula.PositiveQuotientTraceComparisonProof
import Langlands.Analysis.Local.QuotientMass

/-! Finite support and distributivity for stable orbital sums. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Classical

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem support_sum {X T : Type} [Group X] [Fintype T]
    (θ : X →* X) (p : X → Prop) (f : X → ℂ)
    (hinv : ∀ x y, p x → p y → IsTwistedConjugate ⊤ θ x y → f x = f y)
    (z : T → X) (hz : ∀ a, p (z a))
    (hd : ∀ a c, IsTwistedConjugate ⊤ θ (z a) (z c) → a = c)
    (hc : ∀ y, p y → f y ≠ 0 → ∃ a, IsTwistedConjugate ⊤ θ (z a) y) :
    Nonempty (SimilitudeFibreRepresentatives θ (fun x => p x ∧ f x ≠ 0)) ∧
    ∀ b : SimilitudeFibreRepresentatives θ (fun x => p x ∧ f x ≠ 0),
      ∑ i, f (b.point i) = ∑ a, f (z a) := by
  classical
  let J := {a : T // f (z a) ≠ 0}
  let e := (Fintype.equivFin J).symm
  let r : SimilitudeFibreRepresentatives θ (fun x => p x ∧ f x ≠ 0) :=
    { count := Fintype.card J
      point := fun i => z (e i)
      mem_fibre := fun i => ⟨hz _, (e i).property⟩
      distinct := fun _ _ h => e.injective (Subtype.ext (hd _ _ h))
      covers := by
        rintro y ⟨hy, hn⟩
        obtain ⟨a, ha⟩ := hc y hy hn
        let j : J := ⟨a, by rwa [hinv _ _ (hz a) hy ha]⟩
        refine ⟨e.symm j, ?_⟩
        rw [e.apply_symm_apply]
        exact ha }
  refine ⟨⟨r⟩, fun b => ?_⟩
  choose g hg using fun i => r.covers _ (b.mem_fibre i)
  choose h hh using fun j => b.covers _ (r.mem_fibre j)
  let u : Fin b.count ≃ Fin r.count :=
    { toFun := g
      invFun := h
      left_inv := fun i => b.distinct _ _ ((hh (g i)).trans (hg i))
      right_inv := fun j => r.distinct _ _ ((hg (h j)).trans (hh j)) }
  calc
    _ = ∑ j, f (r.point j) := Fintype.sum_equiv u _ _ fun i =>
      hinv _ _ (b.mem_fibre i).1 (r.mem_fibre (g i)).1 (hg i).symm
    _ = ∑ j : J, f (z j) := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ a : T with f (z a) ≠ 0, f (z a) :=
      (Finset.sum_subtype _ (fun a => by simp) (fun a => f (z a))).symm
    _ = _ := Finset.sum_filter_of_ne fun _ _ hne => hne

private theorem sum_product {V : Type} (R : Finset V) (n : V → ℕ)
    (L : ∀ v, Fin (n v) → ℂ) (C : ℂ) (g : (∀ v : R, Fin (n v)) → ℂ)
    (h : ∀ a, g a = C * ∏ v : R, L v (a v)) :
    ∑ a, g a = C * ∏ v ∈ R, ∑ j, L v j := by
  classical
  rw [← Finset.prod_attach R (fun v => ∑ j, L v j)]
  change _ = C * ∏ v : R, ∑ j, L v j
  rw [Fintype.prod_sum (fun (v : R) j => L v j), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => h a

private theorem integrable_value {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    (θ : X ≃ₜ* X) {mu : Measure X} (m : SimilitudeLocalOrbitalMeasures θ.toMonoidHom mu)
    (f : X → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) (x : X)
    (hc : IsClosed (TwistedOrbit θ x)) :
    Integrable (twistedOrbitFunction θ.toMonoidHom x f) (m.quotient x) := by
  have := m.centralizerRightInvariant x
  have hreg : (m.quotient x).Regular := (m.compatible x).regular
  have hfin : IsFiniteMeasureOnCompacts (m.quotient x) := by infer_instance
  let C := twistedCentralizer θ.toMonoidHom x
  exact @twistedOrbitFunction_integrable_of_isClosed X _ _ θ x _ _ _ _ hc
    (leftQuotientMeasurableSpace C) (leftQuotient_borelSpace C) (m.quotient x)
    hfin f hf hk

private theorem level_of_average {k : Type} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
    {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (d : SimilitudeTraceNormalization k G i)
    (f : SimilitudeTensorTest k G U) (x : normOneSubgroup k G)
    (hx : similitudeCentralAverage k G i d f.global x ≠ 0) :
    ∀ v ∉ S, atPlace k G (.inr v) x ∈ U.level v := by
  let T := Gm (Spec (CommRingCat.of k))
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let := d.finiteIndex
  let ρ := normalizedPositiveHaarMeasure k G T i d.injective PUnit e d.central
  change (∫ a, f.global (positivePointMap k G T i a * (x : AdelicGroupPoints k G)) ∂ρ) ≠ 0 at hx
  obtain ⟨a, ha⟩ := exists_ne_zero_of_integral_ne_zero hx
  have hT : IsSplitTorus T.toGrp := ⟨PUnit, inferInstance, ⟨e⟩⟩
  rw [f.tensor] at ha
  have h := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul ha)
  intro v hv
  have hm := h v hv
  rwa [atPlace_positivePointMap_mul k G T i hT v a] at hm

/-- The nonzero adelic support is finite and a pointwise factorization sums to
an independent product of the local sums. -/
theorem similitudeFibreProductSummation : SimilitudeFibreProductSummation := by
  intro k _ _ G _ _ S U f i d θ σ p P x hprod hp hc b m F hinv
  let := d.finiteIndex
  let := d.rightInvariant
  let T := Gm (Spec (CommRingCat.of k))
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  have hf := positiveQuotientTraceComparison k G T i d.injective PUnit e d.central f.global
  have hi := fun y hy => integrable_value θ m F hf.1 hf.2.1 y (hc y hy)
  let B := SimilitudeStableOrbitalSum θ.toMonoidHom Measure.haar F p
  suffices hh : ∀ᶠ R : Finset (Langlands.Global.FinitePlace k) in atTop,
      (∃ a : B, a.measures = m) ∧
      ∀ (a : B), a.measures = m →
      ∀ (C : ℂ) (L : ∀ v, PlaceGroupPoints k G (Sum.inr v) → ℂ),
      (∀ y, p y → infinite k G y = infinite k G x →
        (∀ v ∉ R, atPlace k G (.inr v) y = atPlace k G (.inr v) x) →
        m.value F y = C * ∏ v ∈ R, L v (atPlace k G (.inr v) y)) →
      a.value = C * ∏ v ∈ R, ∑ s, L v ((b v).point s) from
    ⟨hh.exists.choose_spec.1, hh.mono fun _ hr => hr.2⟩
  unfold SimilitudeFibreProduct at hprod
  filter_upwards [hprod, eventually_ge_atTop S] with R hR hS
  obtain ⟨z, hz, hd, he⟩ := hR.2 b
  have hcov : ∀ y, p y → m.value F y ≠ 0 → ∃ a, IsTwistedConjugate ⊤ θ.toMonoidHom (z a) y := by
    intro y hy hn
    obtain ⟨u, hu, hfu⟩ := m.exists_ne_zero_of_value_ne_zero hn
    obtain ⟨a, ha⟩ := he u (hp y u hy hu) fun v hv =>
      level_of_average d f u hfu v (fun h => hv (hS h))
    exact ⟨a, ha.trans hu.symm⟩
  obtain ⟨⟨r⟩, hr⟩ := support_sum θ.toMonoidHom p (m.value F) hinv z (fun a => (hz a).1) hd hcov
  refine ⟨⟨⟨m, hi, hinv, r⟩, rfl⟩, ?_⟩
  rintro ⟨m', _, _, r'⟩ hm C L hL
  change m' = m at hm
  subst m'
  refine (hr r').trans (sum_product R (fun v => (b v).count)
    (fun v j => L v ((b v).point j)) C _ ?_)
  intro a
  obtain ⟨hza, hinfty, hv, hout⟩ := hz a
  rw [hL _ hza hinfty hout, ← Finset.prod_attach R]
  exact congrArg (C * ·) (Finset.prod_congr rfl fun v _ => congrArg (L v) (hv v))

end Langlands.BaseChange.Unitary
