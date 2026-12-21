import Langlands.Endoscopy.Classification.AubertRepresentatives
import Langlands.Endoscopy.Classification.AubertOrbit

/-! # Independent changes of rational representatives on both sides -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory TraceFormula BaseChange SimultaneousTransfer QuotientIntegration
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe m n
variable {A : LocalGroup.{m}} {B : LocalGroup.{n}} {θ : MulAut A.X}

namespace Orbit
variable (p : Orbit A θ) (g : A.X)

/-- Use conjugation on the centralizer and left translation on its left quotient. -/
def conjugateMeasure : OrbitMeasure A.haar (twistedCentralizer θ.toMonoidHom
    (twistedConj θ.toMonoidHom g p.point)) := by
  let := p.second
  let m : OrbitMeasure A.haar (twistedCentralizer θ.toMonoidHom p.point) := p.measure
  let c := twistedCentralizerConj θ.toMonoidHom g p.point
  let q := twistedQuotientConj θ.toMonoidHom g p.point
  let := isMulRightInvariant_map c m.dh
  refine { closed := ?_, dh := m.dh.map c, haar := c.isHaarMeasure_map m.dh,
           ν := m.ν.map q, compat := ?_ }
  · have he : (twistedCentralizer θ.toMonoidHom (twistedConj θ.toMonoidHom g p.point) : Set A.X) =
        (fun x => g * x * g⁻¹) ⁻¹' (twistedCentralizer θ.toMonoidHom p.point : Set A.X) := by
      ext x
      exact ⟨fun h => (c.symm ⟨x,h⟩).property, fun h => by
        have hx := (c ⟨g * x * g⁻¹,h⟩).property
        change g⁻¹ * (g * x * g⁻¹) * g ∈ _ at hx
        rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at hx⟩
    rw [he]
    exact m.closed.preimage (by fun_prop)
  · exact isCompatible_twistedQuotientConj θ.toMonoidHom g p.point m.dh
      A.haar m.ν m.compat

/-- Change the point and transport the two measures, keeping the multiplier. -/
def conjugate : Orbit A θ := by
  let := p.second
  refine {point := twistedConj θ.toMonoidHom g p.point, measure := p.conjugateMeasure g,
          discriminant := p.discriminant, positive := p.positive, integrable := ?_}
  intro f
  let e := (twistedQuotientConj θ.toMonoidHom g p.point).toMeasurableEquiv
  refine (integrable_map_equiv (μ := p.measure.ν) e
    (weightedOrbit (TwistedSpace.ofAut θ) (twistedConj θ.toMonoidHom g p.point) le_rfl 1 f)).mpr ?_
  suffices weightedOrbit (TwistedSpace.ofAut θ) (twistedConj θ.toMonoidHom g p.point) le_rfl 1 f ∘ e =
      weightedOrbit (TwistedSpace.ofAut θ) p.point le_rfl 1 f by
    erw [this]
    exact p.integrable f
  have hk (x : A.X) : (TwistedSpace.ofAut θ).centralizer x ≤
      (1 : A.X →* ℂˣ).ker := fun _ _ => rfl
  erw [weightedOrbit, dite_eq_left (hk _), weightedOrbit, dite_eq_left (hk _)]
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (1 : ℂ) * f (twistedConj θ.toMonoidHom (g⁻¹ * x) (twistedConj θ.toMonoidHom g p.point)) =
      1 * f (twistedConj θ.toMonoidHom x p.point)
    rw [twistedConj_mul, mul_inv_cancel_left]

theorem corresponds_conjugate : p.Corresponds (τ := θ) (ContinuousMulEquiv.refl _)
    (fun _ => rfl) (p.conjugate g) := by
  let c := twistedCentralizerConj θ.toMonoidHom g p.point
  let := (p.conjugateMeasure g).closed.locallyCompactSpace
  have h : Calibrated c p.measure.dh (p.conjugateMeasure g).dh :=
    Calibrated.of_map c.continuous.measurable rfl
  exact ⟨rfl,g,rfl,h⟩

end Orbit

section Lists
variable {s : Finset (Orbit A θ)} (g : s → A.X)
    (hs : ∀ (i j : s) (x : A.X), twistedConj θ.toMonoidHom x i.val.point = j.val.point → i = j)

include hs in
private theorem separated_conjugates (i j : s) (x : A.X)
    (h : twistedConj θ.toMonoidHom x (i.val.conjugate (g i)).point =
      (j.val.conjugate (g j)).point) : i = j := by
  change twistedConj θ.toMonoidHom x (twistedConj θ.toMonoidHom (g i) i.val.point) =
      twistedConj θ.toMonoidHom (g j) j.val.point at h
  apply hs i j (g i * x * (g j)⁻¹)
  rw [← twistedConj_mul, ← twistedConj_mul, h, twistedConj_mul, mul_inv_cancel, twistedConj_one]

private def relist : s ↪ Orbit A θ where
  toFun i := i.val.conjugate (g i)
  inj' i j h := separated_conjugates g hs i j 1
    ((twistedConj_one _ _).trans (congrArg Orbit.point h))

private def relistEquiv : s ≃ s.attach.map (relist g hs) :=
  Equiv.ofBijective (fun x => ⟨relist g hs x, Finset.mem_map_of_mem _ (Finset.mem_attach _ _)⟩) (by
    refine ⟨fun i j h => (relist g hs).injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨z,rfl⟩)

include hs in
private theorem separated_relist (i j : ↥(s.attach.map (relist g hs))) (x : A.X)
    (h : twistedConj θ.toMonoidHom x i.val.point = j.val.point) : i = j := by
  obtain ⟨i,rfl⟩ := (relistEquiv g hs).surjective i
  obtain ⟨j,rfl⟩ := (relistEquiv g hs).surjective j
  exact congrArg _ (separated_conjugates g hs i j x h)

end Lists

namespace Row
variable {R : Row A B θ} (hR : R.Separated) (g : R.source → A.X) (h : R.target → B.X)

/-- Use arbitrary simultaneous choices of conjugating elements. -/
def conjugate : Row A B θ where
  source := R.source.attach.map (relist g hR.1)
  target := R.target.attach.map (relist h hR.2)
  nonempty := R.nonempty.attach.map
  factor := Function.extend (relist g hR.1) (fun i => R.factor i.val) (fun _ => 1)

def changeConjugate : R.Change (θ := θ) (τ := θ) (ContinuousMulEquiv.refl _) (fun _ => rfl)
    (ContinuousMulEquiv.refl _) (conjugate hR g h) where
  src := relistEquiv g hR.1
  tgt := relistEquiv h hR.2
  factor i := ((relist g hR.1).injective.extend_apply (fun i => R.factor i.val) (fun _ => 1) i).symm
  twisted i := i.val.corresponds_conjugate (g i)
  stable j := j.val.corresponds_conjugate (h j)

theorem separated_conjugate : (conjugate hR g h).Separated :=
  ⟨separated_relist g hR.1, separated_relist h hR.2⟩

end Row

theorem replete_saturation {rows : Set (Row A B θ)} (hs : ∀ R ∈ rows, R.Separated) :
    Replete (saturation rows) := by
  intro R hr
  change RepresentativeClosure rows R at hr
  have hl : R.Separated := by
    cases hr with
    | base h => exact hs _ h
    | change _ h _ => exact h
  refine ⟨hl, fun g h => ?_⟩
  let c := Row.changeConjugate hl g h
  exact ⟨_, RepresentativeClosure.change hr (Row.separated_conjugate hl g h) c,
    c, fun _ => rfl, fun _ => rfl⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
