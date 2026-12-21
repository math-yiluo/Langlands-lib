import Langlands.Endoscopy.Classification.SwapPrincipal

/-! # Transport of measured rational orbits into principal packet coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory TraceFormula BaseChange QuotientIntegration SimultaneousTransfer HarmonicAnalysis
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe g h k

variable {L : LocalGroup.{g}} {M : LocalGroup.{h}} {N : LocalGroup.{k}}
    {θ : MulAut L.X} {τ : MulAut M.X} {σ : MulAut N.X}

/-- Coordinates preserving the twist and the ambient Haar normalization. -/
structure OrbitChart (L : LocalGroup.{g}) (M : LocalGroup.{h}) (θ : MulAut L.X) (τ : MulAut M.X) where
  e : L.X ≃ₜ* M.X
  twist : ∀ x, e (θ x) = τ (e x)
  haar : Measure.map e L.haar = M.haar

theorem Calibrated.of_map {G : Type g} [TopologicalSpace G] [MeasurableSpace G]
    {H : Type h} [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [Nonempty H]
    [MeasurableSpace H] [BorelSpace H] {e : G → H} {μ : Measure G} {ν : Measure H}
    (he : Measurable e) (h : Measure.map e μ = ν) : Calibrated e μ ν := by
  obtain ⟨K⟩ := (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts H))
  exact ⟨K, (Measure.map_apply he K.isCompact.measurableSet).symm.trans (congrArg (· K) h)⟩

namespace OrbitChart
variable (C : OrbitChart L M θ τ) [SecondCountableTopology M.X]

/-- Push forward both parts of the Weil integration formula. -/
def mapMeasure [SecondCountableTopology L.X] (δ : L.X)
    (m : OrbitMeasure L.haar (twistedCentralizer θ.toMonoidHom δ)) :
    OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom (C.e δ)) := by
  let c := twistedCentralizerEquiv C.e θ.toMonoidHom τ.toMonoidHom C.twist δ
  let q := twistedOrbitQuotientEquiv C.e θ.toMonoidHom τ.toMonoidHom C.twist δ
  let := isMulRightInvariant_map c m.dh
  refine { closed := ?_, dh := Measure.map c m.dh, haar := c.isHaarMeasure_map m.dh,
           ν := Measure.map q m.ν, compat := ?_ }
  · have h : (twistedCentralizer τ.toMonoidHom (C.e δ) : Set M.X) =
        C.e '' (twistedCentralizer θ.toMonoidHom δ : Set L.X) := by
      ext z
      constructor
      · intro hz
        obtain ⟨y,hy⟩ := c.surjective ⟨z,hz⟩
        exact ⟨y,y.property,congrArg Subtype.val hy⟩
      · rintro ⟨y,hy,rfl⟩
        exact (c ⟨y,hy⟩).property
    rw [h]
    exact C.e.toHomeomorph.isClosedMap _ m.closed
  · rw [← C.haar]
    exact isCompatible_map_twistedOrbit C.e θ.toMonoidHom τ.toMonoidHom C.twist δ
      L.haar m.dh m.ν m.compat

private theorem weight_one (θ : MulAut L.X) (δ : L.X) (f : L.X → ℂ) :
    weightedOrbit (TwistedSpace.ofAut θ) δ le_rfl 1 f = twistedOrbitFunction θ.toMonoidHom δ f := by
  have hw : (TwistedSpace.ofAut θ).centralizer δ ≤ (1 : L.X →* ℂˣ).ker := fun _ _ => rfl
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    unfold weightedOrbit
    rw [dite_eq_left hw, descend_mk]
    exact one_mul _

/-- Change coordinates without changing the discriminant. -/
def push (p : Orbit L θ) : Orbit M τ := by
  let := p.second
  refine { point := C.e p.point, measure := C.mapMeasure p.point p.measure,
           discriminant := p.discriminant, positive := p.positive, integrable := ?_ }
  intro f
  have h := p.integrable (Hecke.TestFunction.pullback C.e.toHomeomorph f)
  rw [weight_one (L := L)] at h
  rw [weight_one (L := M)]
  exact (integrable_and_twistedOrbitalIntegral_map_equiv C.e θ.toMonoidHom τ.toMonoidHom
    C.twist p.point p.measure.ν f).1.mpr h

theorem push_injective : Function.Injective C.push := by
  rintro @⟨s,δ,m,d,hd,i⟩ @⟨s',δ',m',d',hd',i'⟩ h
  have hp : C.e δ = C.e δ' := congrArg Orbit.point h
  obtain rfl := C.e.injective hp
  have hd : d = d' := congrArg Orbit.discriminant h
  subst d'
  have he : C.mapMeasure δ m = C.mapMeasure δ m' := by
    unfold push at h
    injection h
  have hc := (twistedCentralizerEquiv C.e θ.toMonoidHom τ.toMonoidHom C.twist δ).toHomeomorph
    |>.toMeasurableEquiv.measurableEmbedding.map_injective
  have hq := (twistedOrbitQuotientEquiv C.e θ.toMonoidHom τ.toMonoidHom C.twist δ)
    |>.toMeasurableEquiv.measurableEmbedding.map_injective
  have hh : m.dh = m'.dh := hc (congrArg OrbitMeasure.dh he)
  have hv : m.ν = m'.ν := hq (congrArg OrbitMeasure.ν he)
  have hm : m = m' := by
    cases m
    cases m'
    cases hh
    cases hv
    rfl
  subst m'
  rfl

/-- The embedding on measured orbits does not merge terms in a finite sum. -/
def embed : Orbit L θ ↪ Orbit M τ := ⟨C.push, C.push_injective⟩

omit [SecondCountableTopology M.X] in
private theorem calibrated_cast {Z : Type g} [MeasurableSpace Z] (μ : Measure Z)
    {x y : M.X} (p : x = y) (n : OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom x))
    (a : Z → twistedCentralizer τ.toMonoidHom x) (ha : μ.map a = n.dh)
    (b : Z → twistedCentralizer τ.toMonoidHom y) (hb : ∀ z, (b z).val = (a z).val) :
    μ.map b = (p ▸ n : OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom y)).dh := by
  subst y
  exact (congrArg (Measure.map · μ) (funext fun z => Subtype.ext (hb z))).trans ha

omit [SecondCountableTopology M.X] in
private theorem sameOrbit_map {Z : Type g} [MeasurableSpace Z] (μ : Measure Z)
    [SecondCountableTopology N.X] {x : M.X} {y : N.X}
    (m : OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom x))
    (n : OrbitMeasure N.haar (twistedCentralizer σ.toMonoidHom y))
    (e : M.X ≃ₜ* N.X) (he : ∀ z, e (τ z) = σ (e z)) (hp : e x = y)
    (a : Z → twistedCentralizer τ.toMonoidHom x) (hma : Measurable a) (ha : μ.map a = m.dh)
    (b : Z → twistedCentralizer σ.toMonoidHom y) (hb : μ.map b = n.dh)
    (h : ∀ z, e (a z).val = (b z).val) :
    SameOrbit (L := M) (M := N) (θ := τ) (τ := σ) e he m n := by
  have p : y = twistedConj σ.toMonoidHom 1 (e x) := hp.symm.trans (twistedConj_one _ _).symm
  let c := (twistedCentralizerEquiv e τ.toMonoidHom σ.toMonoidHom he x).trans
    (TraceFormula.twistedCentralizerConj σ.toMonoidHom 1 (e x))
  let n' : OrbitMeasure N.haar (twistedCentralizer σ.toMonoidHom
    (twistedConj σ.toMonoidHom 1 (e x))) := p ▸ n
  let := n'.closed.locallyCompactSpace
  refine ⟨1,p,Calibrated.of_map c.continuous.measurable ?_⟩
  change m.dh.map c = n'.dh
  erw [← ha, Measure.map_map c.continuous.measurable hma]
  apply calibrated_cast (τ := σ) (M := N) μ p n b hb
  intro z
  change (1 : N.X)⁻¹ * e (a z).val * 1 = (b z).val
  rw [inv_one, one_mul, mul_one, h]

theorem corresponds (p : Orbit L θ) : p.Corresponds C.e C.twist (C.push p) := by
  let := p.second
  let c := twistedCentralizerEquiv C.e θ.toMonoidHom τ.toMonoidHom C.twist p.point
  exact ⟨rfl, sameOrbit_map (M := L) (N := M) p.measure.dh p.measure (C.push p).measure
    C.e C.twist rfl id measurable_id Measure.map_id c rfl (fun _ => rfl)⟩

/-- Both charts use the original measure on the same rational centralizer. -/
theorem change [SecondCountableTopology N.X] (D : OrbitChart L N θ σ)
    (e : M.X ≃ₜ* N.X) (he : ∀ x, e (τ x) = σ (e x)) (h : ∀ x, e (C.e x) = D.e x)
    (p : Orbit L θ) : (C.push p).Corresponds e he (D.push p) := by
  let a := twistedCentralizerEquiv C.e θ.toMonoidHom τ.toMonoidHom C.twist p.point
  let b := twistedCentralizerEquiv D.e θ.toMonoidHom σ.toMonoidHom D.twist p.point
  exact ⟨rfl, sameOrbit_map (M := M) (N := N) p.measure.dh (C.push p).measure (D.push p).measure
    e he (h _) a a.continuous.measurable rfl b rfl (fun z => h z.val)⟩

end OrbitChart
end Langlands.Endoscopy.Classification.PrincipalCuts
