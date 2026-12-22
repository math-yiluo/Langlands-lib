import Langlands.Endoscopy.GeometricTransfer.ArchTranspose

/-! # Archimedean induction and restriction on local quotients -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
open ArchIntegrals Weighted.OrbitalGerm HaarLine

universe u v w
variable {A B : ArchOrbital.{u,u,u}} {P : Type v} {Q : Type w}
  [TopologicalSpace P] [TopologicalSpace Q]

/-- Class parameters on points and on regular indices, with smooth localization. -/
structure Parameter (A : ArchOrbital.{u,u,u}) (P : Type v) [TopologicalSpace P] where
  point : A.X → P
  index : A.tests.Index → P
  cut : ∀ X : Set P, X.Finite → A.Cutoffs (point ⁻¹' X) (near index X)

namespace Parameter

variable (p : Parameter A P)

/-- Distributions supported in a finite union of parameter fibers. -/
def finiteSupport := A.geometric (fun x => p.point ⁻¹' {x})

theorem mem_finiteSupport {d : A.Q →L[ℂ] ℂ} : d ∈ p.finiteSupport ↔
    ∃ X : Set P, X.Finite ∧ d ∈ A.supported (p.point ⁻¹' X) := by
  have he : ∀ X : Set P, (⋃ x ∈ X, p.point ⁻¹' {x}) = p.point ⁻¹' X := by
    intro X
    ext y
    simp
  change (∃ X : Set P, X.Finite ∧ d ∈ A.supported (⋃ x ∈ X, p.point ⁻¹' {x})) ↔ _
  simp only [he]

/-- Finite orbit covers and constancy on each orbit identify the two support conditions. -/
theorem finiteSupport_eq {ι : Type*} (orbit : ι → Set A.X) (rep : ι → P)
    (constant : ∀ i x, x ∈ orbit i → p.point x = rep i)
    (cover : ∀ x, ∃ s : Set ι, s.Finite ∧ p.point ⁻¹' {x} ⊆ ⋃ i ∈ s, orbit i) :
    p.finiteSupport = A.geometric orbit := by
  classical
  apply le_antisymm
  · intro d hd
    obtain ⟨X, hX, hx⟩ := p.mem_finiteSupport.mp hd
    choose s hs hc using cover
    refine ⟨⋃ x ∈ X, s x, hX.biUnion (fun x _ => hs x), A.supported_mono ?_ hx⟩
    intro y hy
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hc (p.point y) (show y ∈ p.point ⁻¹' {p.point y} from rfl))
    exact mem_iUnion₂.mpr ⟨i, mem_iUnion₂.mpr ⟨_, hy, hi⟩, hi'⟩
  · rintro d ⟨s, hs, hd⟩
    refine p.mem_finiteSupport.mpr ⟨rep '' s, hs.image _, A.supported_mono ?_ hd⟩
    intro y hy
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hy
    exact ⟨i, hi, (constant i y hi').symm⟩

end Parameter

/-- A restriction in chosen measures, with normalized evaluation formula on the
ambient-regular locus and the map of class parameters from the Levi. -/
structure Restriction (p : Parameter A P) (q : Parameter B Q) where
  map : A.Q →L[ℂ] B.Q
  up : Q → P
  continuous_up : Continuous up
  regular : Set B.tests.Index
  detects : ∀ Y : Set Q, Y.Finite → Detects B.tests (near q.index Y) regular
  eval : ∀ j ∈ regular, ∃ i, p.index i = up (q.index j) ∧
    ∃ c : ℂ, ∀ f : A.Q, B.tests.eval j (map f) = c * A.tests.eval i f

namespace Restriction
variable {p : Parameter A P} {q : Parameter B Q} (R : Restriction p q)
  {X : Set P} {Y : Set Q} (hX : X.Finite) (hY : Y.Finite) (h : MapsTo R.up Y X)

include hX hY h in
theorem kernel : A.germKernel (p.point ⁻¹' X) ≤
    (B.germKernel (q.point ⁻¹' Y)).comap R.map.toLinearMap := by
  apply (p.cut X hX).restrict_kernel (q.cut Y hY) R.map R.regular (R.detects Y hY)
  intro U hU
  obtain ⟨L, hL, hLU⟩ := mem_comap.mp hU
  have ht : R.up ⁻¹' L ∈ 𝓝ˢ Y := mem_nhdsSet_iff_forall.mpr fun y hy =>
    (R.continuous_up.tendsto y) (mem_nhdsSet_iff_forall.mp hL _ (h hy))
  refine mem_comap.mpr ⟨R.up ⁻¹' L, ht, ?_⟩
  intro j hj hr
  obtain ⟨i, hi, c, hc⟩ := R.eval j hr
  refine ⟨i, hLU ?_, c, hc⟩
  change p.index i ∈ L
  rw [hi]
  exact hj

/-- Levi restriction descends to the local quotients. -/
def localRestriction : A.Local (p.point ⁻¹' X) →L[ℂ] B.Local (q.point ⁻¹' Y) :=
  localMap R.map (R.kernel hX hY h)

/-- Induction on the continuous dual with prescribed parameter support. -/
def induce : B.supported (q.point ⁻¹' Y) →ₗ[ℂ] A.supported (p.point ⁻¹' X) :=
  transpose R.map (R.kernel hX hY h)

theorem induce_local (d : B.Local (q.point ⁻¹' Y) →L[ℂ] ℂ) :
    R.induce hX hY h (B.supportedEquiv _ d) =
      A.supportedEquiv _ (d.comp (R.localRestriction hX hY h)) :=
  transpose_local R.map (R.kernel hX hY h) d

/-- Induction for finite support without fixing a parameter set in advance. -/
def induceAll : q.finiteSupport →ₗ[ℂ] p.finiteSupport where
  toFun d := ⟨d.val.comp R.map, by
    obtain ⟨Y, hY, hd⟩ := q.mem_finiteSupport.mp d.property
    exact p.mem_finiteSupport.mpr ⟨_, hY.image R.up,
      (R.induce (hY.image R.up) hY (mapsTo_image R.up Y) ⟨d.val, hd⟩).property⟩⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

variable {D : Submodule ℂ (A.Q →L[ℂ] ℂ)} {E : Submodule ℂ (B.Q →L[ℂ] ℂ)}
  (hD : D = A.supported (p.point ⁻¹' X)) (hE : E = B.supported (q.point ⁻¹' Y))

/-- Transport induction to support spaces identified by semisimple parameters. -/
def induceOver : E →ₗ[ℂ] D where
  toFun d := ⟨d.val.comp R.map, by
    rw [hD]
    exact (R.induce hX hY h ⟨d.val, hE ▸ d.property⟩).property⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M]
    (dg : Measure G) (dm : Measure M) [dg.IsHaarMeasure] [dm.IsHaarMeasure]

/-- Induction with the dual Haar lines. -/
def measuredInduction : E ⊗[ℂ] DualMes M →ₗ[ℂ] D ⊗[ℂ] DualMes G :=
  withDualMes (V := ↥D) (W := ↥E) dg dm (R.induceOver hX hY h hD hE)

theorem measuredInduction_pairing (d : E ⊗[ℂ] DualMes M) (f : A.Q ⊗[ℂ] Mes G) :
    pairing (D := ↥D) (V := A.Q) dg (A.pairMap D) (R.measuredInduction hX hY h hD hE dg dm d) f =
    pairing (D := ↥E) (V := B.Q) dm (B.pairMap E) d (withMes dg dm R.map.toLinearMap f) := by
  change (distCoord dg D (withDualMes (V := ↥D) (W := ↥E) dg dm (R.induceOver hX hY h hD hE) d)).val
    (testCoord dg A.Q f) = (distCoord dm E d).val
      (testCoord dm B.Q (withMes dg dm R.map.toLinearMap f))
  rw [withDualMes_coord, withMes_coord]
  rfl

end Restriction
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
