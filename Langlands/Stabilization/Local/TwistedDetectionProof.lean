import Langlands.Stabilization.Local.TwistedDetection
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Stabilization.Local.EpsilonGermProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

/-! # Localizing Levi separation and selecting projected evaluations -/

noncomputable section
open Classical Filter Topology
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

private theorem finite_selection {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (g : V →ₗ[ℂ] V) (a : I → V) (U : Set I) (R : Submodule ℂ V) [FiniteDimensional ℂ R]
    (h : (Submodule.span ℂ (a '' U)).map g = R) :
    ∃ P : Set I, P.Finite ∧ P ⊆ U ∧ P.ncard = Module.finrank ℂ R ∧
      (Submodule.span ℂ (a '' P)).map g = R := by
  let v : U → V := fun i => g (a i.val)
  have hv : Submodule.span ℂ (Set.range v) = R := by
    rw [Submodule.map_span] at h
    have he : Set.range v = g '' (a '' U) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨a i, ⟨i, i.property, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    exact he ▸ h
  obtain ⟨κ, b, hb, he, hi⟩ := exists_linearIndependent' ℂ v
  have hsp := he.trans hv
  let w : κ → R := fun j => ⟨v (b j), by
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self _)⟩
  have hi' : LinearIndependent ℂ w := LinearIndependent.of_comp R.subtype hi
  let _ : Finite κ := hi'.finite
  let _ := Fintype.ofFinite κ
  let c : κ → I := fun j => (b j).val
  have hc : Function.Injective c := Subtype.val_injective.comp hb
  refine ⟨Set.range c, Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (b j).property
  · rw [Set.ncard_range_of_injective hc, Nat.card_eq_fintype_card, ← hsp]
    exact (finrank_span_eq_card hi).symm
  · rw [Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    exact hsp

private theorem span_supported {A : Tests.{0,0}} {Y : Type*} [TopologicalSpace Y]
    (p : A.Index → Y) (V : Set Y) (U : Set A.Index) (h : U ⊆ p ⁻¹' V) :
    regularSpan A U ≤ supportedOn A p V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  apply le_iSup (fun c : V => geometricAt A (Endoscopy.Weighted.classFilter p c.val)) ⟨p i, h hi⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hf
  exact hw (show i ∈ p ⁻¹' W from (show p i ∈ W from mem_of_mem_nhds hW))

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {Y : Type*} [TopologicalSpace Y] [ZeroDimensionalSpace Y]

private theorem detect_open (L : SourceLevi X M) (A : Coordinates M Y) (U : Set Y)
    (hU : IsOpen U) (f : M.tests.Q)
    (hf : ∀ i ∈ L.L.regular, A.index i ∈ U → M.tests.eval i f = 0)
    (i : Regular M.α) (hi : A.index i ∈ U) : M.tests.eval i f = 0 := by
  obtain ⟨V, hc, hv, hV⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (hU.mem_nhds hi)
  let P := sourceTests M.d A.P
  have hz : P.project hc f = 0 := by
    obtain ⟨g, hg⟩ := M.tests.kernel.mkQ_surjective (P.project hc f)
    have hk : g ∈ M.tests.kernel := by
      apply leviSeparation X.G M.G X.α M.α L.L M.D M.d
      intro j
      change M.tests.eval j.val (M.tests.kernel.mkQ g) = 0
      rw [hg]
      refine (P.eval_project hc f j.val).trans ?_
      split
      · exact hf _ j.property (hV ‹P.index j.val ∈ V›)
      · rfl
    rw [← hg]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hk
  have he := P.eval_project hc f i
  rw [hz, map_zero] at he
  split at he
  · exact he.symm
  · exact False.elim (‹P.index i ∉ V› hv)

set_option maxHeartbeats 500000 in
theorem twistedDetection : TwistedDetectionStatement := by
  intro dim supp F _ _ _ _ _ X M L Y _ _ _ A
  have det (C : Set Y) : Detects M.tests (regularNear M.tests A.index C) L.L.regular := by
    intro f hf
    obtain ⟨U, hU, hu⟩ := mem_comap.mp hf
    obtain ⟨V, ho, hc, hv⟩ := mem_nhdsSet_iff_exists.mp hU
    refine mem_comap.mpr ⟨V, mem_nhdsSet_iff_exists.mpr ⟨V, ho, hc, Set.Subset.rfl⟩, ?_⟩
    exact fun i hi => detect_open L A V ho f (fun j hj h => hu (hv h) hj) i hi
  refine ⟨detect_open L A, det, ?_⟩
  intro y S hS W hW
  let N := regularNear M.tests A.index {y}
  let g := shalikaProjection M.tests A.index {y}
  let R := geometricAt M.tests N
  have hd : FiniteDimensional ℂ (LocalTests M.tests N) := (dim A y).1
  let e : Module.Dual ℂ (LocalTests M.tests N) ≃ₗ[ℂ] R :=
    (vanishing M.tests N).dualQuotEquivDualAnnihilator
  have hR : FiniteDimensional ℂ R := Module.Finite.equiv e
  have laws := ordinaryShalikaLaws M.tests Y A.index {y} (Set.finite_singleton y)
  obtain ⟨V, hV, hv⟩ := (laws.2.1 S).mp hS
  let U := W ∩ A.index ⁻¹' V
  have hu : U ∈ N := inter_mem hW (preimage_mem_comap hV)
  have hm : (regularSpan M.tests (U ∩ L.L.regular)).map g = R := by
    apply le_antisymm
    · rintro _ ⟨mass, _, rfl⟩
      exact laws.2.2.1.1 (LinearMap.mem_range_self _ _)
    · intro τ hτ
      obtain ⟨mass, hmass, _, he⟩ := (laws.2.2.2.2 g laws.2.2.1).2 L.L.regular (det {y})
        S hS U hu τ (laws.1.le hτ)
      exact ⟨mass, hmass, he⟩
  obtain ⟨P, hp, hsub, hn, hproj⟩ := finite_selection g M.tests.eval (U ∩ L.L.regular) R hm
  refine ⟨P, hp, fun i hi => ⟨(hsub hi).1.1, (hsub hi).2⟩, ?_, ?_, ?_⟩
  · exact hn.trans (e.finrank_eq.symm.trans Subspace.dual_finrank_eq)
  · have hs := span_supported (A := M.tests) A.index V P (fun _ h => (hsub h).1.2)
    exact fun _ h => hv (hs h)
  · rw [(supp (Epsilon.exceptional ordinaryShalikaLaws) A).2.1 y, ← laws.1]
    exact hproj

end Langlands.Stabilization.Local.Twisted
