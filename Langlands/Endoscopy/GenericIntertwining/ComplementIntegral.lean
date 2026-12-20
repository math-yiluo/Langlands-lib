import Langlands.Endoscopy.GenericIntertwining.ComplementMeasure
import Langlands.Endoscopy.GenericIntertwining.WeylProductMeasure
import Langlands.Representation.Aubert.General.StandardLeviJacquetFiniteLength

/-! # From the root subgroup integral to the Weyl quotient integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory Aubert.General HarmonicAnalysis.SmoothWeakIntegral QuotientIntegration

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E : Parabolic G}
    {V : Type v} [AddCommGroup V] [Module ℂ V]

theorem Parabolic.radical_eval (hD : Jacquet.Localization.IsLimitOfCompactSubgroups D.N)
    (π : Representation ℂ D.M V) (f : D.sections π) (n : D.N) (x : G) :
    D.eval π f ((n : G) * x) = D.eval π f x := by
  let i := Subgroup.inclusion D.split.unipotent_le
  have hn : D.half.toMonoidHom (i n) = 1 := by
    obtain ⟨K, hK, hsub⟩ := hD {n} isCompact_singleton
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact closedHalfCharacter_eq_one_of_compact D.N D.P D.closed D.split.le_normalizer
      (i.comp K.subtype) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      ⟨n, hsub rfl⟩
  have hp : D.split.projection (i n) = 1 := D.split.projection_unipotent n
  have he : D.eval π f ((n : G) * x) =
      (D.half.toMonoidHom (i n) : ℂ) • π (D.split.projection (i n)) (D.eval π f x) :=
    f.1.2 (i n) x
  rw [he, hn, hp, map_one, Units.val_one, one_smul]
  rfl

namespace Lift

variable {w : Lift D E} {U : Subgroup E.N}

/-- The unnormalized intertwining operator, integrated in a subgroup of
the target radical. The representation used to test convergence is the
original inducing action. -/
def RadicalIntegral (w : Lift D E) (π : Representation ℂ D.M V) {U : Subgroup E.N}
    [MeasurableSpace U] (η : Measure U)
    (J : (D.ind π).IntertwiningMap (E.ind (w.act π))) : Prop :=
  ∀ (f : D.sections π) (g : G), HasIntegral π η
    (fun u : U => D.eval π f (w.rep⁻¹ * ((u : E.N) : G) * g)) (E.eval (w.act π) (J f) g)

variable [MeasurableSpace w.domain] [BorelSpace w.domain] [MeasurableSpace U] [BorelSpace U]

/-- Transport the measure without imposing a normalization. -/
def quotientMeasure (w : Lift D E) [MeasurableSpace w.domain] {U : Subgroup E.N}
    [MeasurableSpace U] (η : Measure U) : Measure w.domain :=
  η.map fun u : U => leftQuotientMap w.kernel (u : E.N)

variable [SecondCountableTopology G]

theorem realizes_iff_radicalIntegral (c : ClosedComplement w.kernel U)
    (hD : Jacquet.Localization.IsLimitOfCompactSubgroups D.N)
    (π : Representation ℂ D.M V) (η : Measure U)
    (J : (D.ind π).IntertwiningMap (E.ind (w.act π))) :
    w.Realizes π (w.quotientMeasure η) J ↔ w.RadicalIntegral π η J := by
  let : LocallyCompactSpace E.N := E.closed.locallyCompactSpace
  let : SecondCountableTopology E.N := TopologicalSpace.Subtype.secondCountableTopology (E.N : Set G)
  apply forall_congr'
  intro f
  apply forall_congr'
  intro g
  let H : w.domain → V := descend w.kernel
    (fun y : E.N => D.eval π f (w.rep⁻¹ * y * g)) (by
      intro a y
      let n : D.N := ⟨w.rep⁻¹ * (a.val : G) * (w.rep⁻¹)⁻¹, a.property⟩
      change D.eval π f (w.rep⁻¹ * ((a.val : G) * y) * g) = _
      rw [show w.rep⁻¹ * ((a.val : G) * y) * g =
        (n : G) * (w.rep⁻¹ * y * g) by simp [n, mul_assoc], Parabolic.radical_eval hD])
  refine (hasWeylIntegral_iff_of_formula (f := D.eval π f) H (fun _ => rfl)).trans ?_
  exact hasIntegral_map_equiv_iff (ρ := π) c.quotient.toMeasurableEquiv η H _

theorem quotientMeasure_invariant [T2Space G] (c : ClosedComplement w.kernel U)
    (hE : Jacquet.Localization.IsLimitOfCompactSubgroups E.N) (η : Measure U)
    [η.IsHaarMeasure] (g : E.N) :
    MeasurePreserving (rightTranslate w.kernel g) (w.quotientMeasure η) (w.quotientMeasure η) := by
  let : LocallyCompactSpace E.N := E.closed.locallyCompactSpace
  let : SecondCountableTopology E.N := TopologicalSpace.Subtype.secondCountableTopology (E.N : Set G)
  exact c.right_invariant η hE g

end Lift
end Langlands.Endoscopy.GenericIntertwining
