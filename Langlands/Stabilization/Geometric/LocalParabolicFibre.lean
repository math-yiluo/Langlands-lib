import Langlands.Stabilization.Geometric.LocalTestDomain
import Langlands.Stabilization.Ordinary.Local.EllipticFibreAnnihilator
import Langlands.Endoscopy.SimultaneousTransfer.LeviAmbientSemisimple
import Langlands.Endoscopy.GeometricTransfer.AuxiliaryChange

/-! # The induced fibre at a translated unipotent class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.TranslatedUnipotent.InductionTable

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
  {Z J : Type} {T : TranslatedUnipotent X Z J} {laws : DescentLaws.{0}} {P : Type}
  (I : T.InductionTable laws P) (z : Z) (p : P)

/-- The ambient semisimple parameter read on the lower Levi chart. -/
def pullbackParameter : OrbitParameter (I.M p).α (T.centre z).param.T :=
  (I.levi p).parameter (T.centre z).param.P

theorem pullback_jordan :
    JordanParameter (I.M p).α (I.pullbackParameter z p).value := by
  refine ⟨((I.lower p).centre z).param.jordan.decomposes, ?_⟩
  intro s hs v hc hv
  let L := (I.levi p).L
  have hcv : L.chart.i v ∈ (rationalTwist X.α).centralizer (L.chart.j s) := by
    change (rationalTwist X.α).conj (L.chart.i v) (L.chart.j s) = L.chart.j s
    rw [L.chart.conj_i]
    exact congrArg L.chart.j hc
  have huv : unipotentPoint (L.chart.i v) := by
    rw [L.points]
    exact hv.map _
  change (T.centre z).param.P.value (L.chart.j ((rationalTwist (I.M p).α).left v s)) =
    (T.centre z).param.P.value (L.chart.j s)
  rw [L.chart.left]
  exact (T.centre z).param.jordan.constant _ (LeviPerturbation.ambientSemisimple L s hs)
    _ hcv huv

theorem pullback_fibre (s : rationalPoints (I.M p).G)
    (hs : TwistedSemisimple (I.M p).α s) :
    s ∈ ((I.lower p).centre z).param.fibre ((I.lower p).centre z).c ↔
      (I.pullbackParameter z p).value s ∈ ({(T.centre z).c} : Set (T.centre z).param.T) := by
  have ha := LeviPerturbation.ambientSemisimple (I.levi p).L s hs
  rw [(I.lower p).fibre, mem_singleton_iff, ← (I.levi p).L.j_injective.eq_iff,
    I.lifts, ← mem_singleton_iff, ← T.fibre]
  exact and_iff_right ha

/-- The two regular filters give the same geometric distributions downstairs. -/
theorem geometricAt_pullback :
    geometricAt (I.M p).tests (regularNear (I.M p).tests
      (sourceTests (I.M p).d (I.pullbackParameter z p)).index {(T.centre z).c}) =
      geometricAt (I.M p).tests (I.near z p) := by
  have eq : ((I.lower p).centre z).distributions =
      geometricAt (I.M p).tests (I.near z p) := by
    rw [GermCentre.distributions_eq, regularNear_singleton]
  rw [← eq, GermCentre.distributions, sourceOver_eq _ (I.pullbackParameter z p)
    (I.pullback_jordan z p) ((I.lower p).centre z).orbits (I.pullback_fibre z p),
    (sourceTests (I.M p).d (I.pullbackParameter z p)).supported_eq_sum
      (finite_singleton (T.centre z).c), iSup_singleton]
  simp only [regularNear, nhdsSet_singleton]
  rfl

/-- The induced part of the ambient fibre is precisely the span of the
translated parabolic labels. -/
theorem parabolicFibre_eq :
    parabolicFibre (T.centre z) I.levi laws =
      Submodule.span ℂ ((fun j => (T.basis z j).val) '' T.par) := by
  refine Eq.trans ?_ (I.spansInduced LinearMap.id z).symm
  apply iSup_congr
  intro i
  exact congrArg (Submodule.map ((I.levi i).constant laws).dualMap)
    (I.geometricAt_pullback z i)

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {q : H →ₗ[ℂ] X.tests.Q}

theorem parabolicFibre_zero {f : H} (hf : f ∈ T.zeroSpace q)
    {d : Dist X.tests} (hd : d ∈ parabolicFibre (T.centre z) I.levi laws) :
    d (q f) = 0 := by
  rw [I.parabolicFibre_eq] at hd
  have he : Submodule.span ℂ ((fun j => (T.basis z j).val) '' T.par) ≤
      LinearMap.ker (Module.Dual.eval ℂ X.tests.Q (q f)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (T.mem_zeroSpace q).mp hf z j hj
  exact he hd

end Langlands.Stabilization.Geometric.TranslatedUnipotent.InductionTable
