import Langlands.Stabilization.Ordinary.Spectral.SourceConstantTerms
import Langlands.Stabilization.Local.OrbitalExtensionProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction

/-! # The compact cuspidal space in source coordinates -/

noncomputable section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.EpsilonSchwartz
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe y

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

/-- Vanishing of a normalized source orbital integral is invariant under
simultaneous translation, even for independent Haar normalizations. -/
theorem source_orbital_zero (z : centralPoints M.G) (p : Regular M.α)
    (g : SchwartzBruhat (rationalPoints M.G))
    (hg : M.tests.orbital (CentralTranslation.regular M.α z p) g = 0) :
    M.tests.orbital p (CentralTranslation.source M z g) = 0 := by
  let q := CentralTranslation.regular M.α z p
  have hadj : adjointAt M.α q.val = adjointAt M.α p.val :=
    adjointAt_mul_of_mem_center M.α z.property p.val
  have hq := (M.D.model q).represents
  change (endomorphismFixedSubgroup (adjointAt M.α q.val).hom).IsRepresentedBy
    (M.D.model q).i at hq
  rw [hadj] at hq
  have hd : sqrtDiscriminant M.α q.val = sqrtDiscriminant M.α p.val := by
    unfold sqrtDiscriminant adjointDifferential
    rw [hadj]
  change sqrtDiscriminant M.α q.val * orbital (rationalTwist M.α) q.val (M.D.le q)
    (M.D.neutral q) M.D.ω g = 0 at hg
  change sqrtDiscriminant M.α p.val * orbital (rationalTwist M.α) p.val (M.D.le p)
    (M.D.neutral p) M.D.ω (CentralTranslation.source M z g) = 0
  rw [hd] at hg
  rcases mul_eq_zero.mp hg with h | h
  · exact mul_eq_zero_of_left h _
  refine mul_eq_zero_of_right _ (orbital_eq_zero_of_eq (rationalTwist M.α)
    (neutralPoints_eq_of_isRepresentedBy hq (M.D.model p).represents) (M.D.le p) (M.D.le q)
    (M.D.neutral p) (M.D.neutral q) M.D.ω (fun x => ?_) h)
  change g ((rationalTwist M.α).conj x (z.val * p.val)) = _
  rw [rationalTwist_conj_mul M.α z.property]
  rfl

/-- Compact tests whose normalized orbital integrals vanish on every
proper common regular image. -/
def sourceCuspidalTests (M : SourceSpace F) :
    Submodule ℂ (SchwartzBruhat (rationalPoints M.G)) :=
  ⨅ (j : ProperSource M) (p : j.2.val.L.regular),
    LinearMap.ker (M.tests.orbital (j.2.val.L.ambient p))

theorem mem_sourceCuspidalTests {g : SchwartzBruhat (rationalPoints M.G)} :
    g ∈ sourceCuspidalTests M ↔ ∀ (j : ProperSource M) (p : j.2.val.L.regular),
      M.tests.orbital (j.2.val.L.ambient p) g = 0 := by
  simp only [sourceCuspidalTests, Submodule.mem_iInf]
  rfl

variable (hα : M.α = Iso.refl M.G)

include hα in
theorem sourceCuspidalTests_stable (z : Subgroup.center (rationalPoints M.G))
    (g : SchwartzBruhat (rationalPoints M.G)) (hg : g ∈ sourceCuspidalTests M) :
    centralTranslation z g ∈ sourceCuspidalTests M := by
  refine mem_sourceCuspidalTests.mpr fun j p => ?_
  obtain ⟨q, hq⟩ := translate_common_regular hα j.2.val p z⁻¹
  apply source_orbital_zero (sourceCenter M z⁻¹) (j.2.val.L.ambient p) g
  rw [← hq]
  exact mem_sourceCuspidalTests.mp hg j q

theorem sourceCuspidalTests_iff {g : SchwartzBruhat (rationalPoints M.G)} :
    g ∈ sourceCuspidalTests M ↔
      EpsilonBound.Cuspidal (M := M) ((sourceChart M).ofCompact (M.tests.classOf g)) := by
  rw [mem_sourceCuspidalTests]
  constructor
  · intro h R C hC p
    exact ((sourceChart M).eval_ofCompact (C.L.ambient p) (M.tests.classOf g)).trans
      (h ⟨R, C, hC⟩ p)
  · intro h j p
    exact ((sourceChart M).eval_ofCompact (j.2.val.L.ambient p) (M.tests.classOf g)).symm.trans
      (h j.2.val j.2.property p)

theorem sourceCuspidalTests_slices (φ : (twistedHeight M.α).ac) :
    EpsilonBound.Cuspidal (M := M) ((sourceChart M).almost.classOf φ) ↔
      ∀ b, (twistedHeight M.α).slice b φ ∈ sourceCuspidalTests M := by
  constructor
  · intro h b
    refine mem_sourceCuspidalTests.mpr fun j p => ?_
    exact ((sourceChart M).eval_component ((sourceChart M).almost.classOf φ) b
      (j.2.val.L.ambient p)).trans (by rw [h j.2.val j.2.property p, mul_zero])
  · intro h R C hC p
    exact mem_sourceCuspidalTests.mp (h ((sourceChart M).ht (C.L.ambient p))) ⟨R, C, hC⟩ p

variable [CharZero F] (laws : DescentLaws.{0})

theorem sourceCuspidalTests_eq_coannihilator :
    sourceCuspidalTests M = ((EpsilonBound.induced M laws).map
      M.tests.classOf.dualMap).dualCoannihilator := by
  refine le_antisymm ?_ ?_
  · refine Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp ?_
    refine (Submodule.map_le_iff_le_comap (f := M.tests.classOf.dualMap)
      (p := EpsilonBound.induced M laws)).mpr ?_
    unfold EpsilonBound.induced
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨R, C, hC, t, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro g hg
    change t (C.constant laws (M.tests.classOf g)) = 0
    suffices C.constant laws (M.tests.classOf g) = 0 by rw [this, map_zero]
    apply SourceRestriction.eq_of_eval (L := C.L) R.d laws.separation
    intro p
    rw [map_zero, C.eval]
    exact mem_sourceCuspidalTests.mp hg ⟨R, C, hC⟩ p
  · intro g hg
    refine mem_sourceCuspidalTests.mpr fun j p => ?_
    let t := j.1.tests.eval p.val
    have ht : t.comp (j.2.val.constant laws) ∈ EpsilonBound.induced M laws :=
      Submodule.subset_span ⟨j.1, j.2.val, j.2.property, t, rfl⟩
    have hz := (Submodule.mem_dualCoannihilator (Φ :=
      (EpsilonBound.induced M laws).map M.tests.classOf.dualMap) (show M.tests.Test from g)).mp hg
    exact (j.2.val.eval laws p (M.tests.classOf g)).symm.trans
      (hz _ (Submodule.mem_map_of_mem (f := M.tests.classOf.dualMap) ht))

variable {A : ProperSource M → Type y} [∀ j, TopologicalSpace (A j)]
  (P : ∀ j : ProperSource M, OrbitParameter j.1.α (A j))

theorem sourceFamily_kernel :
    constantTermTests (sourceFamily hα laws P) = sourceCuspidalTests M := by
  refine le_antisymm ?_ ?_
  · exact (Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp
      (induced_annihilates_sourceFamily hα laws P)).trans
      (sourceCuspidalTests_eq_coannihilator laws).ge
  · intro g hg
    refine (mem_constantTermTests _).mpr fun j => ?_
    change j.2.val.constant laws (M.tests.classOf g) = 0
    apply SourceRestriction.eq_of_eval (L := j.2.val.L) j.1.d laws.separation
    intro p
    rw [map_zero, SourceLevi.eval]
    exact mem_sourceCuspidalTests.mp hg j p

end Langlands.Stabilization.Ordinary.Spectral
