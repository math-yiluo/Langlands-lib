import Langlands.Stabilization.Ordinary.Local.ParabolicTransfer
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Singular induction through the local test quotient -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Ordinary.TestRestrictions

set_option autoImplicit false

universe u v w l z r

namespace Langlands.Stabilization.Ordinary.Local

/-- Factor first through the germ of the constant term. Only identifying
the inducing distribution with a prescribed transpose needs Levi transfer. -/
theorem singularInduction : SingularInductionStatement.{u,v,w} := by
  intro H _ _ A B m F G C U hnear hdet hmatch
  constructor
  · let q := (vanishing A F).mkQ
    let P := q.comp C
    rintro _ ⟨δ, hδ, rfl⟩
    have hmem : U.dualMap δ ∈ LinearMap.range P.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro f hf
      have hC : C f ∈ vanishing A F := (Submodule.Quotient.mk_eq_zero _).mp hf
      refine (Submodule.mem_dualAnnihilator δ).mp hδ _ (hdet (U f) ?_)
      filter_upwards [hnear _ hC, hmatch f] with y hy he hr
      rw [he hr]
      exact Finset.sum_eq_zero fun i hi => by rw [show A.eval i (C f) = 0 from hy hr hi, mul_zero]
    obtain ⟨φ, hφ⟩ := hmem
    refine ⟨q.dualMap φ, (Submodule.mem_dualAnnihilator _).mpr ?_, hφ⟩
    intro x hx
    change φ (q x) = 0
    dsimp only [q, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  intro T hT δ hδ
  constructor
  · refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
    exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (hnear.transfer_vanishing hT hdet hf)
  apply LinearMap.ext
  intro f
  change δ (U f) = δ (T (C f))
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.mem_dualAnnihilator δ).mp hδ _ (hdet _ ?_)
  filter_upwards [hmatch f] with y he hr
  have h := LinearMap.congr_fun (dualMap_eval hT ⟨y, hr⟩) (C f)
  simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, sub_eq_zero, he hr]
  exact h.symm

/-- Test the span separately at each central translate and on each proper Levi. -/
theorem parabolicVanishing : ParabolicVanishingStatement.{u,v,w,l,z,r} := by
  intro H _ _ Z R L A C F orb par hspan
  have test (f : H) : f ∈ localZero orb par ↔ ∀ z p, C p f ∈ vanishing (A p) (F z p) := by
    rw [localZero, mem_unipotentKernel]
    refine forall_congr' fun z => ?_
    let K := LinearMap.ker (Module.Dual.eval ℂ H f)
    have hzero : (∀ r ∈ par, orb z r f = 0) ↔ Submodule.span ℂ (orb z '' par) ≤ K := by
      rw [Submodule.span_le]
      constructor
      · rintro hf _ ⟨r, hr, rfl⟩
        exact hf r hr
      exact fun hf r hr => hf ⟨r, hr, rfl⟩
    rw [hzero, hspan z, iSup_le_iff]
    refine forall_congr' fun p => ?_
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    constructor
    · exact fun h δ hδ => h ⟨δ, hδ, rfl⟩
    rintro h _ ⟨δ, hδ, rfl⟩
    exact h δ hδ
  refine ⟨test, ?_⟩
  intro f hf z p B G m U hnear hdet hmatch δ hδ
  obtain ⟨τ, hτ, hτδ⟩ :=
    (singularInduction H (A p) B m (F z p) G (C p) U hnear hdet hmatch).1 ⟨δ, hδ, rfl⟩
  change U.dualMap δ f = 0
  rw [← hτδ]
  exact (Submodule.mem_dualAnnihilator τ).mp hτ _ ((test f).mp hf z p)

/-- Singular induction and vanishing on parabolic labels. -/
theorem parabolicTransfer : ParabolicTransferStatement.{u,v,w,l,z,r} :=
  ⟨singularInduction, parabolicVanishing⟩

end Langlands.Stabilization.Ordinary.Local
