import Langlands.Ngo.OrdinarySource
import Langlands.Ngo.OrdinarySingleCountProof
import Langlands.Ngo.OrdinaryNormalizationProof
import Langlands.Ngo.OrdinaryResultantProof

/-! # Specializing and recovering the quantified ordinary comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open CategoryTheory AlgebraicGeometry MeasureTheory Multiplicative Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})
private local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
private local instance : TopologicalSpace (rationalPoints P.J.group.toGrp) :=
  rationalPointTopology P.F P.J.group.X
private local instance : TopologicalSpace (rationalPoints P.K.group.toGrp) :=
  rationalPointTopology P.F P.K.group.X
private local instance : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
private local instance : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _

private theorem disc_test (χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ)
    (hχ : ∀ ψ, P.HasCharacter ψ ↔ ψ = χ) : P.DiscTest χ := by
  let : BorelSpace (rationalPoints P.J.group.toGrp) := ⟨rfl⟩
  let := rationalPoint_isTopologicalGroup P.F P.J.group.toGrp
  let := rationalPoint_locallyCompactSpace P.F P.J.group.toGrp
  let dt : pointMeasure P.J.group := Measure.haar
  have ht : dt.IsHaarMeasure := by unfold dt; infer_instance
  have hn := ordinaryNormalization P dt
  obtain ⟨du, hu, hm⟩ := hn.1.exists
  have hpair := hn.2 du hm
  have hr := ordinaryResultant P
  let a := hr.1.some
  let T := hr.2.1.choose
  let h := hr.2.1.choose_spec
  have hd := hr.2.2 a h
  have hz := hd.2.2.1
  have ho := hd.2.2.2.2.2
  have he : (P.resultant a h).order = (P.exponent : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hz)).symm.trans
      (congrArg Nat.cast ho)
  refine ⟨dt, du, ht, hu, hm, a, T, h, hz, he, ?_⟩
  constructor
  · intro hc
    exact hc dt du hm χ ((hχ χ).mpr rfl) a h
  · intro htest
    apply hpair.mpr
    intro ψ hψ
    have eq := (hχ ψ).mp hψ
    rw [eq, ← ho]
    exact htest

private theorem source_test : P.HasSourceTest := by
  let p := (ordinaryFrames P).1.some
  have hp := ordinaryParameter P
  let C := (hp.2.1 p).some
  let ξ := hp.1.choose
  have hξ : P.IsParameter ξ := hp.1.choose_spec.1
  have hc := hp.2.2.2.1
  let χ := hc.choose
  have hχ : P.HasCharacter χ := hc.choose_spec.1
  have unique (ψ) : P.HasCharacter ψ ↔ ψ = χ :=
    ⟨hc.choose_spec.2 ψ, fun h => h.symm ▸ hχ⟩
  refine ⟨p, C, ξ, χ, hp.2.2.1 ξ hξ p C, ?_, ?_, unique, ?_, P.disc_test χ unique⟩
  · have h := hχ.choose_spec.choose_spec
    have eq : h.choose = ξ := hp.1.choose_spec.2 h.choose
      ⟨hχ.choose, hχ.choose_spec.choose, h.choose_spec.1⟩
    exact eq ▸ h.choose_spec.2
  · exact fun ψ => ⟨hp.1.choose_spec.2 ψ, fun h => h.symm ▸ hξ⟩
  · have hs := ordinarySingleCount P
    let e := hs.1.some
    let ξ' := hs.2.choose
    have h := hs.2.choose_spec.1
    have ht := (h e ξ').mpr rfl
    have eq : ht.choose = ξ := hp.1.choose_spec.2 ht.choose ht.choose_spec.1
    exact ⟨e, ξ', eq ▸ ht.choose_spec.2, h⟩

end OrdinaryPair

/-- Choose the frame and the two normalizations, then test the quantified
comparison at the resulting point of the dual torus. -/
theorem ordinarySource : OrdinarySourceStatement.{u,i,y} := fun P => P.source_test

end Langlands.Ngo
