import Langlands.Covering.KazhdanPatterson.KPCoverGlobalDensity
import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.BaseChange.TwistedCharacter.SemisimpleAdjoint

/-! # Invariant sheets at good regular elements -/

namespace Langlands.KazhdanPatterson

open Function Set BaseChange HarmonicAnalysis.UnitConjugation JacquetLanglands
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- A conjugation-invariant clopen set on which projection is injective. -/
structure IsInvariantSheet {E G : Type*} [Group E] [Group G] [TopologicalSpace E]
    (π : E →* G) (U : Set E) : Prop where
  clopen : IsClopen U
  inv : ∀ a y, a * y * a⁻¹ ∈ U ↔ y ∈ U
  inj : InjOn π U

section Sheet

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace E] {π : E →* G}

theorem IsInvariantSheet.good {U : Set E} (h : IsInvariantSheet π U) {s : E} (hs : s ∈ U) :
    IsGoodCoverElement π s := by
  intro a ha
  exact mul_inv_eq_iff_eq_mul.mp (h.inj ((h.inv a s).mpr hs) hs (by
    rw [map_mul, map_mul, map_inv, ha.eq, mul_inv_cancel_right]))

private theorem shrink_sheet [IsTopologicalGroup E] (hc : π.ker ≤ Subgroup.center E)
    [Finite π.ker] {V : Set E} (hv : IsClopen V) (hi : ∀ a y, a * y * a⁻¹ ∈ V ↔ y ∈ V)
    {s : E} (hs : s ∈ V) (hf : ∀ y ∈ V, π y = π s → y = s) :
    ∃ U, IsInvariantSheet π U ∧ s ∈ U := by
  let K := (π.ker : Set E) \ {1}
  let W : Set E := ⋂ z ∈ K, (fun y => z * y) ⁻¹' Vᶜ
  have hw (y : E) : y ∈ W ↔ ∀ z ∈ K, z * y ∉ V := by simp [W]
  have hk : K.Finite := (Set.toFinite (π.ker : Set E)).sdiff
  have ho : IsClopen W := hk.isClopen_biInter (fun z _ =>
    hv.compl.preimage (continuous_const.mul continuous_id))
  refine ⟨V ∩ W, ⟨hv.inter ho, ?_, ?_⟩, hs, (hw s).mpr ?_⟩
  · intro a y
    rw [mem_inter_iff, mem_inter_iff, hi, hw, hw]
    refine and_congr_right (fun _ => forall_congr' fun z => forall_congr' fun hz => ?_)
    have he : z * (a * y * a⁻¹) = a * (z * y) * a⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, ← Subgroup.mem_center_iff.mp (hc hz.1) a, mul_assoc a z y]
    rw [he, hi]
  · intro x hx y hy he
    by_contra hn
    have hz : y * x⁻¹ ∈ K := ⟨by
      change π (y * x⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel], fun h => hn (mul_inv_eq_one.mp h).symm⟩
    exact (hw x).mp hx.2 _ hz (by simpa only [inv_mul_cancel_right] using hy.1)
  · intro z hz h
    have he := hf _ h (by rw [map_mul, MonoidHom.mem_ker.mp hz.1, one_mul])
    exact hz.2 (mul_right_cancel (he.trans (one_mul s).symm))

end Sheet

private theorem regular_adjoint {F : Type*} [Field F] [CharZero F] {r : ℕ}
    (g : GeneralLinear r F) (hg : IsRegularSemisimple g) :
    Module.End.IsSemisimple (unitConjugationAlgEquiv (F := F) g).toLinearMap := by
  let e := Matrix.toLinAlgEquiv' (n := Fin r) (R := F)
  let u := Units.map e.toMonoidHom g
  have hu : Module.End.IsSemisimple u.val := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (show g.val.charpoly.Separable from hg).squarefree
    change Polynomial.aeval (e g.val) g.val.charpoly = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine (LinearEquiv.isSemisimple_iff _ _ e.toLinearEquiv ?_).mpr
    (isSemisimple_conjugationOnEnd u hu)
  apply LinearMap.ext
  intro X
  change e (g.val * X * (g⁻¹).val) = u.val * e X * (u⁻¹).val
  rw [map_mul, map_mul, ← map_inv]
  rfl

section Window

variable {F A R : Type*} [NontriviallyNormedField F] [NormedRing R]
  [NormedAlgebra F R] [CommGroup A]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)} {s : σ.Extension}

private theorem unique_lift_in_window (B : KPPrincipalWindow (F := F) σ D s)
    (hs : IsGoodCoverElement (projection σ) s) :
    ∀ y ∈ kpSliceSaturation s B.lift, projection σ y = projection σ s → y = s := by
  rintro _ ⟨⟨a, x⟩, rfl⟩ he
  let g := projection σ s
  let v := projection σ a
  let z : B.domain := ⟨0, B.zero_mem⟩
  change projection σ (a * (s * B.lift x) * a⁻¹) = projection σ s at he
  rw [map_mul, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at he
  have hv := B.transport x z v.val (by
    simpa only [kpAffineSlice, z, Subalgebra.coe_zero, add_zero, mul_one, Units.val_mul,
      B.projects, v] using congrArg Units.val he)
  have hvg : g * v * g⁻¹ = v := Units.ext (by exact hv)
  have hcom : Commute g v := mul_inv_eq_iff_eq_mul.mp hvg
  have hl : projection σ (B.lift x) = 1 := by
    apply mul_left_cancel (a := v * g)
    rw [mul_one, mul_assoc, he, hcom.eq]
  have hx : x = z := by
    apply Subtype.ext
    apply Subtype.ext
    apply add_left_cancel (a := (1 : R))
    rw [← B.projects, hl]
    simp [z]
  change a * (s * B.lift x) * a⁻¹ = s
  rw [hx, show B.lift z = 1 from B.lift_zero, mul_one, (hs a hcom.symm).eq,
    mul_inv_cancel_right]

end Window

open Whittaker.BruhatCompatibleSupport

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "Mat" => Matrix (Fin r) (Fin r) F

set_option maxHeartbeats 1500000 in
/-- A good lift of a regular semisimple matrix lies in a clopen invariant sheet. -/
theorem exists_invariantSheet (hr : 0 < r) (hn : (n : F) ≠ 0) (s : σ.Extension)
    (hs : IsGoodCoverElement (projection σ) s) (hreg : IsRegularSemisimple (projection σ s)) :
    letI := D.topology
    ∃ U, IsInvariantSheet (projection σ) U ∧ s ∈ U := by
  let := D.topology
  have := D.isTopologicalGroup
  have := finite_ker_projection σ hn
  let : NeZero r := ⟨hr.ne'⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  have hα := regular_adjoint _ hreg
  have hg := kpSemisimpleLifts_lmul σ (s := s) hα
  obtain ⟨E⟩ := exists_coverExponentialChart σ D hn (fun a => Subtype.ext a.property)
  obtain ⟨L⟩ := exists_coverSemisimpleSlice σ D s E hα
  obtain ⟨B⟩ := exists_kpPrincipalWindow σ D s hg hα L.isOpen_domain L.zero_mem
    (fun u y hy => (L.conj_mem_iff u y).mpr hy) L.lift L.continuous_lift L.projects L.lift_zero L.lift_conj
  refine shrink_sheet σ.ker_projection_le_center B.clopen_range
    (mem_kpSliceSaturation_conj_iff s B.lift) ?_ (unique_lift_in_window B hs)
  refine ⟨(1, ⟨0, B.zero_mem⟩), ?_⟩
  simp [groupSliceConjugation, kpTranslatedSlice]
  exact B.lift_zero

end Langlands.KazhdanPatterson
