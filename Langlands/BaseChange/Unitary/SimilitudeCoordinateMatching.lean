import Langlands.BaseChange.Unitary.SimilitudeCoordinateSatake
import Langlands.BaseChange.Unitary.SimilitudeCoordinateOrbits
import Langlands.BaseChange.Unitary.SimilitudeFieldUnitMatching
import Langlands.BaseChange.Unitary.SimilitudeStableFunctionals
import Batteries.Tactic.OpenPrivate

/-! # Invariance of regular stable matching under changes of coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 150000
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private theorem inverse_preserving {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure G} {ν : Measure H}
    {g : G ≃ₜ* H} (h : MeasurePreserving g μ ν) : MeasurePreserving g.symm ν μ := by
  refine ⟨g.symm.continuous.measurable, ?_⟩
  rw [← h.map_eq, Measure.map_map (show Measurable g.symm from g.symm.continuous.measurable) h.measurable,
    show g.symm ∘ g = id from funext g.symm_apply_apply, Measure.map_id]

private theorem map_square {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    [BorelSpace A] [BorelSpace B] [BorelSpace C] [BorelSpace D]
    {f : A ≃ₜ* B} {g : B ≃ₜ* D} {u : A ≃ₜ* C} {v : C ≃ₜ* D} {μ : Measure A}
    (h : ∀ z, g (f z) = v (u z)) : (μ.map f).map g = (μ.map u).map v := by
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable g := g.continuous.measurable
  have hu : Measurable u := u.continuous.measurable
  have hv : Measurable v := v.continuous.measurable
  rw [Measure.map_map hg hf, Measure.map_map hv hu, show g ∘ f = v ∘ u from funext h]

private theorem centralizer_val {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {θ : G →* G} {σ : H →* H} {μ : Measure G} {ν : Measure H}
    {X : Set G} {Y : Set H} (a : OrbitalCoordinateEquiv θ σ μ ν X Y) (x : Y)
    (z : twistedCentralizer θ (a.fibre.symm x).val) :
    (a.centralizer x z).val = a.group z.val := rfl

namespace SimilitudeDatumEquiv
variable {F K : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} {E : UnramifiedSimilitudeDatum K n}
    (e : SimilitudeDatumEquiv D E)

/-- The inverse change of coordinates on the stable class. -/
def ordinary (γ : D.base.G) : OrbitalCoordinateEquiv (MonoidHom.id E.base.G) (MonoidHom.id D.base.G)
    E.base.normalizedHaar D.base.normalizedHaar {x | E.base.IsStablyConjugate (e.base.group γ) x}
      {x | D.base.IsStablyConjugate γ x} where
  group := e.base.group.symm
  twist _ := rfl
  haar := inverse_preserving e.base.haar
  mem x := by
    change D.base.IsStablyConjugate γ (e.base.group.symm x) ↔ _
    rw [← e.base.stable, e.base.group.apply_symm_apply]
    rfl

/-- The inverse change of coordinates on the norm fibre. -/
def twisted (γ : D.base.G) : OrbitalCoordinateEquiv E.action.toMonoidHom D.action.toMonoidHom
    E.upper.normalizedHaar D.upper.normalizedHaar {x | E.IsNormOf (e.base.group γ) x}
      {x | D.IsNormOf γ x} where
  group := e.upper.group.symm
  twist x := by
    apply e.upper.group.injective
    change e.upper.group (e.upper.group.symm (E.action x)) = e.upper.group (D.action _)
    rw [e.action, e.upper.group.apply_symm_apply, e.upper.group.apply_symm_apply]
  haar := inverse_preserving e.upper.haar
  mem x := by
    change D.IsNormOf γ (e.upper.group.symm x) ↔ _
    rw [← e.isNormOf, e.upper.group.apply_symm_apply]
    rfl

def reference (γ : D.base.G) : E.base.centralizer (e.base.group γ) ≃ₜ* D.base.centralizer γ :=
  subgroupContinuousMulEquiv e.base.group.symm _ _ fun x => by
    simp only [SimilitudeModel.centralizer, Subgroup.mem_centralizer_singleton_iff]
    rw [← e.base.group.injective.eq_iff, map_mul, map_mul, e.base.group.apply_symm_apply]

omit [NeZero n] in
private theorem reference_val (γ : D.base.G) (z : E.base.centralizer (e.base.group γ)) :
    e.base.group (e.reference γ z).val = z.val := e.base.group.apply_symm_apply _

theorem matching {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G}
    (h : RegularStableMatching D (e.base.pullback f) (e.upper.pullback φ)) :
    RegularStableMatching E f φ := by
  intro γ' hγ'
  obtain ⟨γ, rfl⟩ := e.base.group.surjective γ'
  have hγ := (e.base.regular γ).mp hγ'
  refine ⟨E.base.nonempty_ordinaryRepresentatives hγ', E.nonempty_twistedRepresentatives hγ', ?_⟩
  intro rF rL μ hμ hF hL
  refine ⟨E.exists_regularOrbitalMeasures hγ' μ hF hL, ?_⟩
  intro oF oL ho
  obtain ⟨hi,hj⟩ := unramifiedSimilitudeRegularOrbitalIntegrability E
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let x := rF.rep i
    have hx : E.base.IsRegularSemisimple x.val := by
      rw [SimilitudeModel.IsRegularSemisimple, ← (hF x).property]
      exact E.base.unitary.isRegularSemisimple_conj hγ' _
    exact hi x.val hx f _ (oF.haar x) (oF.rightInvariant x) _ (oF.compatible x)
  · intro i
    let δ := rL.rep i
    have hδ : E.upper.IsRegularSemisimple (E.norm δ.val) := by
      rw [SimilitudeModel.IsRegularSemisimple, ← (hL δ).property]
      exact E.upper.unitary.isRegularSemisimple_conj (E.regular_baseChange hγ') _
    exact hj δ.val hδ φ _ (oL.haar δ) (oL.rightInvariant δ) _ (oL.compatible δ)
  let a := e.ordinary γ
  let b := e.twisted γ
  let c := e.reference γ
  let kF (x : {x | D.base.IsStablyConjugate γ x}) : {g : D.base.H //
      MulAut.conj g (D.base.matrixUnit γ) = D.base.matrixUnit x.val} :=
    ⟨e.base.ambient.symm (hF (a.fibre.symm x)).val, by
      apply (e.base.conj_iff _ _ _).mp
      rw [e.base.ambient.apply_symm_apply, ← e.base.matrixUnit, ← e.base.matrixUnit]
      exact (hF (a.fibre.symm x)).property⟩
  let kL (x : {x | D.IsNormOf γ x}) : {g : D.upper.H //
      MulAut.conj g (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm x.val)} :=
    ⟨e.upper.ambient.symm (hL (b.fibre.symm x)).val, by
      apply (e.upper.conj_iff _ _ _).mp
      rw [e.upper.ambient.apply_symm_apply, ← e.upper.matrixUnit, ← e.upper.matrixUnit,
        e.baseChange, e.norm]
      exact (hL (b.fibre.symm x)).property⟩
  have heq := (h γ hγ).2.2 (a.reps rF) (b.reps rL) (μ.map c) (c.isHaarMeasure_map μ) kF kL
  rw [← a.sum rF oF (e.base.pullback f) f (fun x => congrArg f (e.base.group.apply_symm_apply x)),
    ← b.sum rL oL (e.upper.pullback φ) φ (fun x => congrArg φ (e.upper.group.apply_symm_apply x))]
  refine (heq.2 (a.measures oF) (b.measures oL) ⟨?_, ?_⟩).2.2
  · intro x
    change (oF.centralizer (a.fibre.symm x)).map (a.centralizer x) = _
    rw [ho.1]
    apply map_square
    intro z
    apply Subtype.ext
    rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
      SimilitudeModel.coe_centralizerIdEquiv]
    rw [centralizer_val]
    have ha : a.group = e.base.group.symm := rfl
    rw [ha]
    rw [SimilitudeModel.coe_centralizerIdEquiv]
    apply e.base.group.injective
    rw [e.base.group.apply_symm_apply]
    apply E.base.matrixUnit_injective
    conv_rhs => rw [e.base.matrixUnit]
    rw [SimilitudeModel.centralizerConj_matrixUnit,
      SimilitudeModel.centralizerConj_matrixUnit, MulAut.conj_apply, MulAut.conj_apply,
      map_mul, map_mul, map_inv, ← e.base.matrixUnit (c z).val]
    simp only [kF, c, e.reference_val, MulEquiv.apply_symm_apply]
  · intro x
    change (oL.centralizer (b.fibre.symm x)).map (b.centralizer x) = _
    rw [ho.2]
    apply map_square
    intro z
    apply Subtype.ext
    rw [centralizer_val]
    have hb : b.group = e.upper.group.symm := rfl
    rw [hb]
    apply e.upper.group.injective
    rw [e.upper.group.apply_symm_apply]
    apply E.upper.matrixUnit_injective
    conv_rhs => rw [e.upper.matrixUnit]
    refine (E.twistedCentralizerConj_matrixUnit hγ' (hL (b.fibre.symm x)).val
      (hL (b.fibre.symm x)).property (b.fibre.symm x).property.1 z).trans ?_
    refine Eq.trans ?_ (congrArg e.upper.ambient (D.twistedCentralizerConj_matrixUnit hγ
      (kL x).val (kL x).property x.property.1 (c z))).symm
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, e.ambientExtend,
      ← e.base.matrixUnit (c z).val]
    simp only [kL, c, e.reference_val, MulEquiv.apply_symm_apply]

end SimilitudeDatumEquiv
end Langlands.BaseChange.Unitary
