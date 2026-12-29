import Langlands.Stabilization.Local.TwistedMap

/-! # Geometric evaluation of the twisted local map -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Filter _root_.Topology Classical
attribute [local instance] twistedPointTotallyDisconnected

universe z w r
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {Y : Type z} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]
  {C : ComparisonInputs t L} {A : Coordinates M Y} {B : Coordinates X Z}

private theorem admissible_iff [ZeroDimensionalSpace Z] [T2Space Z]
    (hs : TwistedSupportStatement.{w}) (he : Epsilon.ExceptionalStatement.{0,0,w})
    (sep : Special t → SeparatesTheta X B.P.value) (f : X.tests.Q) :
    f ∈ tests t B.P.value ↔ Admissible t f := by
  rw [(hs he B).2.2 t f]
  by_cases h : Special t
  · have fibre (e) (he' : e ∈ thetaF X) :
        semisimpleFibre (M := X) B.P (B.P.value e) =
          {s | TwistedSemisimple X.α s ∧ geometricConjugate X.α e s} := by
      ext s
      exact and_congr_right (fun hss => sep h e he' s hss)
    simp only [exceptional, h, ↓reduceIte]
    constructor
    · intro hf _ e he'
      rw [← fibre e he']
      exact hf _ ⟨e, he', rfl⟩
    · rintro hf _ ⟨e, he', rfl⟩
      rw [fibre e he']
      exact hf h e he'
  · simp [exceptional, h, Admissible]

private theorem LocalData.detects (D : LocalData C A B) (y : Y) :
    Detects M.tests (regularNear M.tests A.index {y}) L.L.regular := by
  change Detects M.tests (comap A.index (𝓝ˢ {y})) L.L.regular
  rw [nhdsSet_singleton]
  intro f hf
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hf
  obtain ⟨V, hv, ho, hy⟩ := mem_nhds_iff.mp hU
  have hc : Continuous A.index := A.P.continuous.comp continuous_subtype_val
  change ∀ᶠ i in comap A.index (𝓝 y), M.tests.eval i f = 0
  filter_upwards [preimage_mem_comap (m := A.index) (ho.mem_nhds hy)] with i hi
  by_contra hne
  obtain ⟨j, hj, hjv, hjn⟩ := D.dense.exists_mem_open
    ((ho.preimage hc).inter (D.nonzero f)) ⟨i, hi, hne⟩
  exact hjn (hu (show j ∈ A.index ⁻¹' U from hv hjv) hj)

private theorem LocalData.span_le (D : LocalData C A B) :
    regularSpan M.tests L.L.regular ≤ supportedOn M.tests A.index D.E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  apply (le_iSup (fun c : D.E =>
    geometricAt M.tests (Endoscopy.Weighted.classFilter A.index c.val))
    ⟨A.index i, D.regular i hi⟩)
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hf
  exact hu (show i ∈ A.index ⁻¹' U from (show A.index i ∈ U from mem_of_mem_nhds hU))

private def LocalData.geometric (D : LocalData.{z,w,r} C A B) :
    Epsilon.GeometricData.{0,0,0,z,w,r} (chart M) X.tests A.index B.index
      (exceptional t B.P.value) L.L.regular C.invariant.integral (C.E.integral C.stable) where
  param := A.param
  E := D.E
  support := D.span_le
  detects := D.detects
  finite := D.finite
  germs := D.germs

theorem twistedMap : TwistedMapStatement.{z,w,r} := by
  intro hM hX hex hg hp he hm hq hs ht F _ _ _ _ _ X M t L C
    Y _ _ _ Z _ _ _ A B sep D θ hout
  have hreal := hm (hg.2.2 hs ht) (hp.1 hs) (hp.2 hq) he.1 (he.2 hs)
    (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
    C.invariant.integral (C.E.integral C.stable) D.geometric θ hout
  refine ⟨admissible_iff (B := B) hX (hg.2.1 ht) sep, hreal, ?_⟩
  intro δ hδ
  rw [(hM hex A).1] at hδ
  obtain ⟨⟨R, hR⟩, ev⟩ := he.1 (chart M) A.index A.param
  obtain ⟨fin, hsum, _⟩ := (ev R hR).2 δ hδ
  refine ⟨fin, fun f => ?_⟩
  exact (congrArg (fun u => u (epsilon C B f)) hsum.symm).trans
    (hreal.2.2.1 R hR f δ hδ)

end Langlands.Stabilization.Local.Twisted
