import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactDescent

/-! # Small split norm congruence subgroups of a cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Metric Set _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection)

section SplitLevel

variable {R E : Type*} [NormedRing R] [IsUltrametricDist R] [Group E]
  {q : E →* Rˣ} (D : LocalSplitData q) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

/-- Intersect a norm congruence level with the splitting domain and lift it to the cover. -/
def coverNormUnit : @OpenSubgroup E _ D.topology := by
  let := D.topology
  exact openSubgroupImage (subgroupNormUnit D.base.toSubgroup hr hr₁) D.lift
    D.isOpenEmbedding_lift

variable (hrD : (normUnitCongruence (R := R) hr.le hr₁ : Set Rˣ) ⊆ D.base)

/-- A norm congruence level contained in the splitting domain is isomorphic to its lift. -/
def coverNormUnitEquiv :
    letI := D.topology
    normUnitOpenSubgroup (A := R) hr hr₁ ≃ₜ* coverNormUnit D hr hr₁ := by
  let := D.topology
  exact (subgroupNormUnitEquiv D.base.toSubgroup hr hr₁ hrD).trans
    (openSubgroupImageEquiv (subgroupNormUnit D.base.toSubgroup hr hr₁) D.lift
      D.isOpenEmbedding_lift)

@[simp]
theorem coverNormUnitEquiv_apply_val (u : normUnitOpenSubgroup (A := R) hr hr₁) :
    (coverNormUnitEquiv D hr hr₁ hrD u).val = D.lift ⟨u.val, hrD u.property⟩ :=
  rfl

@[simp]
theorem coverNormUnitEquiv_projects (u : normUnitOpenSubgroup (A := R) hr hr₁) :
    q (coverNormUnitEquiv D hr hr₁ hrD u).val = u.val :=
  D.projects ⟨u.val, hrD u.property⟩

include hrD in
theorem isCompact_coverNormUnit [ProperSpace R] :
    @IsCompact E D.topology (coverNormUnit D hr hr₁ : Set E) := by
  let := D.topology
  change IsCompact (D.lift '' (subgroupNormUnit D.base.toSubgroup hr hr₁ : Set D.base))
  exact (isCompact_subgroupNormUnit D.base.toSubgroup hr hr₁ hrD).image
    D.isOpenEmbedding_lift.continuous

end SplitLevel

section Conjugation

variable {R E : Type*} [NormedRing R] [Group E] {q : E →* Rˣ}

/-- The splitting intertwines all conjugations whose two base endpoints are
sufficiently close to one. -/
def HasSmallLiftConjugation (D : LocalSplitData q) : Prop :=
  ∃ ε > (0 : ℝ), ∀ (a : E) (u v : D.base),
    ‖(u.val : R) - 1‖ ≤ ε → ‖(v.val : R) - 1‖ ≤ ε →
    v.val = q a * u.val * (q a)⁻¹ → D.lift v = a * D.lift u * a⁻¹

end Conjugation

section Exponential

attribute [local instance] trivialCoefficientAction

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [hChar : CharZero F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [hAlg : NormedAlgebra F R] [CompleteSpace R]
  [hFin : FiniteDimensional F R] [IsUltrametricDist R]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)}

include hChar hAlg hFin in
/-- On small norms the splitting agrees with the equivariant cover exponential.
Injectivity of the base exponential chart identifies the two logarithms after conjugation. -/
theorem coverSmallLiftConjugation (L : CoverExponentialChart σ D) :
    HasSmallLiftConjugation D := by
  let := D.topology
  obtain ⟨C, hC, hC0, hCinv, hCexp⟩ := invariantExponentialDomain F R
  let W : Set R := Subtype.val '' (L.lift ⁻¹' range D.lift)
  have hW : IsOpen W := L.isOpen_domain.isOpenMap_subtype_val _
    (D.isOpenEmbedding_lift.isOpen_range.preimage L.isOpenEmbedding_lift.continuous)
  have hW0 : (0 : R) ∈ W := ⟨⟨0, L.zero_mem⟩, ⟨1, D.lift.map_one.trans L.lift_zero.symm⟩, rfl⟩
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.mem_nhds_iff.mp ((hW.inter hC.isOpen).mem_nhds ⟨hW0, hC0⟩)
  obtain ⟨η, hη, hExp⟩ := smallExponentialSubalgebra (F := F) (A := R)
  let ε := min (δ / 2) η
  have hε : 0 < ε := lt_min (half_pos hδ) hη
  have hεBall : closedBall (0 : R) ε ⊆ W ∩ C :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))).trans hBall
  obtain ⟨e, he⟩ := (hExp ε hε (min_le_right _ _)).2 ⊤ isClosed_univ
  have hLift (u : D.base) (hu : ‖(u.val : R) - 1‖ ≤ ε) :
      ∃ x : L.domain, x.val ∈ C ∧ L.lift x = D.lift u := by
    let b : (closedBall (0 : R) ε ∩ ((⊤ : Subalgebra F R) : Set R) : Set R) :=
      ⟨(u.val : R) - 1, mem_closedBall_zero_iff.mpr hu, trivial⟩
    let z := e.symm b
    have hz : z.val ∈ W ∩ C := hεBall z.property.1
    obtain ⟨x, ⟨w, hw⟩, hx⟩ := hz.1
    refine ⟨x, hx.symm ▸ hz.2, ?_⟩
    rw [← hw]
    apply congrArg D.lift
    apply Subtype.ext
    apply Units.ext
    have hproj := congrArg (fun y : σ.Extension => (projection σ y : R)) hw
    change (projection σ (D.lift w) : R) = (projection σ (L.lift x) : R) at hproj
    rw [D.projects, L.projects, hx] at hproj
    have hExpz := he z
    rw [show e z = b from e.apply_symm_apply b] at hExpz
    exact hproj.trans (sub_left_inj.mp hExpz.symm)
  refine ⟨ε, hε, fun a u v hu hv huv => ?_⟩
  obtain ⟨x, hxC, hx⟩ := hLift u hu
  obtain ⟨y, hyC, hy⟩ := hLift v hv
  let g := projection σ a
  let x' : L.domain := ⟨conjugationHomeomorph g x.val, (L.conj_mem_iff g _).mpr x.property⟩
  have hx'C : x'.val ∈ C := (hCinv g _).mpr hxC
  have hx' : L.lift x' = a * D.lift u * a⁻¹ := (L.lift_conj a x).trans (by rw [hx])
  have hp : projection σ (L.lift x') = projection σ (L.lift y) := by
    rw [hx', hy, map_mul, map_mul, map_inv, D.projects, D.projects, huv]
  have hxy : x' = y := by
    apply Subtype.ext
    let X : C := ⟨x'.val, hx'C⟩
    let Y : C := ⟨y.val, hyC⟩
    let f (z : C) := NormedSpace.exp (z : R) - 1
    have hf : f X = f Y := by
      change NormedSpace.exp x'.val - 1 = NormedSpace.exp y.val - 1
      rw [← L.projects x', ← L.projects y, hp]
    exact congrArg (fun t : C => t.val) (hCexp.injective hf)
  exact hy.symm.trans ((congrArg L.lift hxy).symm.trans hx')

end Exponential

end Langlands.KazhdanPatterson
