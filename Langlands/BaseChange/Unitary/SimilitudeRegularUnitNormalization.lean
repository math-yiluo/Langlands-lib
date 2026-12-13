import Langlands.BaseChange.Unitary.SimilitudeRegularFibreLimits
import Langlands.Analysis.Local.QuotientMass

/-! # The nonzero hyperspecial unit and the extraction scalar -/

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open Complex MeasureTheory Set Topology

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

section Positivity

variable {G : Type*} [Group G] {θ : G →* G} {x : G} {f : G → ℂ}

private theorem re_orbit_nonneg (h : ∀ g, 0 ≤ (f g).re)
    (q : LeftQuotient (twistedCentralizer θ x)) :
    0 ≤ (twistedOrbitFunction θ x f q).re := by
  induction q using Quotient.inductionOn with
  | h g => exact h (twistedConj θ g x)

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem re_orbital_pos (hθ : Continuous θ) (hf : Continuous f)
    (hn : ∀ g, 0 ≤ (f g).re) (g : G) (hg : 0 < (f (twistedConj θ g x)).re)
    {ν : Measure (LeftQuotient (twistedCentralizer θ x))} [ν.IsOpenPosMeasure]
    (hi : Integrable (twistedOrbitFunction θ x f) ν) :
    0 < (twistedOrbitalIntegral θ x ν f).re := by
  let W := {u : G | 0 < (f (twistedConj θ u x)).re}
  have hW : IsOpen W := isOpen_lt continuous_const
    (Complex.continuous_re.comp (hf.comp ((continuous_inv.mul continuous_const).mul hθ)))
  let U := leftQuotientMap (twistedCentralizer θ x) '' W
  have hU : IsOpen U := (leftQuotient_isOpenQuotientMap _).isOpenMap _ hW
  have hUne : U.Nonempty := ⟨_, g, hg, rfl⟩
  have hsub : U ⊆ Function.support (fun q => (twistedOrbitFunction θ x f q).re) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (show 0 < (f (twistedConj θ u x)).re from hu).ne'
  have hr : (∫ q, (twistedOrbitFunction θ x f q).re ∂ν) =
      (twistedOrbitalIntegral θ x ν f).re := integral_re hi
  rw [← hr, integral_pos_iff_support_of_nonneg (re_orbit_nonneg hn) hi.re]
  exact (hU.measure_pos ν hUne).trans_le (measure_mono hsub)

end Positivity

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

namespace SimilitudeRegularFibreMeasures

variable {γ : D.base.G} {hγ : D.base.IsRegularSemisimple γ}
  {a : SimilitudeRegularFibreChoices D γ} (o : SimilitudeRegularFibreMeasures D γ hγ a)

/-- The contribution of one representative to the ordinary unit sum. -/
def ordinaryUnitTerm (i : Fin a.ordinary.count) : ℂ :=
  twistedOrbitalIntegral (MonoidHom.id D.base.G) (a.ordinary.rep i).val
    (o.ordinary.quotient (a.ordinary.rep i)) D.base.sphericalUnit

/-- The ordinary hyperspecial unit sum is positive on the real axis at a
regular element in the hyperspecial group. -/
theorem ordinarySum_unit_re_pos (hK : γ ∈ D.base.K.subgroup) :
    0 < (o.ordinarySum D.base.sphericalUnit).re := by
  classical
  let θ := MonoidHom.id D.base.G
  let f := D.base.sphericalUnit
  let I := o.ordinaryUnitTerm
  have hn (g : D.base.G) : 0 ≤ (f g).re := by
    classical
    change 0 ≤ (if g ∈ D.base.K.subgroup then (1 : ℂ) else 0).re
    split_ifs <;> simp
  have hi := (o.hasIntegrableOrbits f D.upper.sphericalUnit).1
  have hγf : D.base.IsStablyConjugate γ γ := ⟨rfl, 1, by simp⟩
  obtain ⟨i, g, -, hg⟩ := a.ordinary.covers ⟨γ, hγf⟩
  have hp : 0 < (I i).re := by
    let := o.ordinary.rightInvariant (a.ordinary.rep i)
    let : (o.ordinary.quotient (a.ordinary.rep i)).IsOpenPosMeasure :=
      (o.ordinary.compatible (a.ordinary.rep i)).isOpenPosMeasure
    refine re_orbital_pos continuous_id f.continuous hn g ?_ (hi i)
    change 0 < (f (twistedConj θ g (a.ordinary.rep i).val)).re
    rw [show twistedConj θ g (a.ordinary.rep i).val = γ from hg]
    change 0 < (if γ ∈ D.base.K.subgroup then (1 : ℂ) else 0).re
    rw [ite_eq_left hK, Complex.one_re]
    exact zero_lt_one
  have he (j : Fin a.ordinary.count) : 0 ≤ (I j).re := by
    have hr : (∫ q, (twistedOrbitFunction θ (a.ordinary.rep j).val f q).re
        ∂o.ordinary.quotient (a.ordinary.rep j)) = (I j).re := integral_re (hi j)
    rw [← hr]
    exact integral_nonneg (re_orbit_nonneg hn)
  have hs : o.ordinarySum f = ∑ j, I j := by
    simp only [ordinarySum, ConjugacyRepresentatives.signedOrbitalIntegral, one_mul, I, ordinaryUnitTerm, f]
  rw [hs, Complex.re_sum]
  exact Finset.sum_pos' (fun j _ => he j) ⟨i, Finset.mem_univ _, hp⟩

/-- A comparison scalar valid on the hyperspecial units at a regular point
in the hyperspecial group is one if the regular unit fundamental lemma holds. -/
theorem scalar_eq_one_of_unit
    (hUnit : UnramifiedSimilitudeRegularUnitFundamentalLemma.{0, 0, 0, 0, 0, 0, 0}
      (F := F) (n := n))
    (hK : γ ∈ D.base.K.subgroup) {c : ℂ}
    (h : o.twistedSum D.upper.sphericalUnit = c * o.ordinarySum D.base.sphericalUnit) :
    c = 1 := by
  have hu := (hUnit D γ hγ).2.2 a.ordinary a.twisted a.reference a.referenceHaar
    a.ordinaryFrame a.twistedFrame
  have he : o.ordinarySum D.base.sphericalUnit = o.twistedSum D.upper.sphericalUnit :=
    (hu.2 o.ordinary o.twisted ⟨o.ordinaryTransport, o.twistedTransport⟩).2.2
  have hn : o.ordinarySum D.base.sphericalUnit ≠ 0 := by
    intro hz
    have hp := o.ordinarySum_unit_re_pos hK
    rw [hz, Complex.zero_re] at hp
    exact lt_irrefl 0 hp
  apply mul_right_cancel₀ hn
  rw [one_mul, ← h, he]

end SimilitudeRegularFibreMeasures

end

end Langlands.BaseChange.Unitary
