import Langlands.Stabilization.Geometric.LocalSourceSupport
import Langlands.Stabilization.Geometric.LocalTestDomain

/-! # Fixed central character tests in the compact source quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  {V : Set (HeightImage X.α)} (s : HeightSection (twistedHeight X.α) C.Z V)

/-- Restrict a central character test to a section of the central heights
and extend by zero to get a compact test on the group. -/
def sectionTest (s : HeightSection (twistedHeight X.α) C.Z V) :
    C.compactTests →ₗ[ℂ] SchwartzBruhat (rationalPoints X.G) := by
  let D := twistedHeight X.α
  let b := V.indicator (fun _ => (1 : ℂ))
  refine LinearMap.codRestrict _ ((D.cut b).comp (D.ac.subtype.comp C.compactTests.subtype)) ?_
  intro f
  change D.cut b f.val.val ∈ schwartzBruhatSubmodule _
  obtain ⟨K, hk, hK⟩ := (mem_centralCompact.mp f.property).2
  obtain ⟨U, hu, hU⟩ := C.compact_section s hk
  refine ⟨?_, hu.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hu.isClosed)⟩
  · obtain ⟨W, hw⟩ := (cut_mem_ac D b f.val).1
    exact HarishChandraSchwartz.IsBiInvariant.isLocallyConstant hw
  · intro x hx
    change b (D.height x) * f.val.val x ≠ 0 at hx
    refine hU x ?_ ?_
    · have hn : x ∈ tsupport f.val.val :=
        subset_closure (show x ∈ Function.support f.val.val from right_ne_zero_of_mul hx)
      obtain ⟨z, hz, y, hy, rfl⟩ := hK hn
      exact ⟨⟨z, hz⟩, y, hy, rfl⟩
    · by_contra h
      exact hx (by rw [show b (D.height x) = 0 from indicator_of_notMem h _, zero_mul])

def sectionClass (s : HeightSection (twistedHeight X.α) C.Z V) :
    C.compactTests →ₗ[ℂ] X.tests.Q := X.tests.classOf.comp (C.sectionTest s)

variable {H : SourceHeight X} (E : H.Evaluations)

theorem section_row (f : C.compactTests) (p : Regular X.α) :
    E.row p (C.sectionClass s f) =
      if (twistedHeight X.α).height p.val ∈ V then E.eval p (C.values (C.includeCompact f))
      else 0 := by
  split
  · next hp =>
    refine (C.eval_on_section E (C.includeCompact f) (C.sectionTest s f) ?_ p hp).symm
    intro x hx
    change f.val.val x =
      V.indicator (fun _ => (1 : ℂ)) ((twistedHeight X.α).height x) * f.val.val x
    rw [indicator_of_mem hx, one_mul]
  · next hp =>
    have he := C.eval_on_section E (T := Vᶜ) 0 (C.sectionTest s f) (by
      intro x hx
      change (0 : ℂ) =
        V.indicator (fun _ => (1 : ℂ)) ((twistedHeight X.α).height x) * f.val.val x
      rw [indicator_of_notMem hx, zero_mul]) p hp
    rw [map_zero, map_zero] at he
    exact he.symm

theorem section_kernel (h : C.Compatible E) (f : C.compactTests) :
    (∀ p : Regular X.α, E.row p (C.sectionClass s f) = 0) ↔
      ∀ p : Regular X.α, E.eval p (C.values (C.includeCompact f)) = 0 := by
  constructor
  · intro hf p
    obtain ⟨z, hz⟩ := s.covers p.val
    have hh := hf (C.shift z p)
    rw [C.section_row s E, ite_eq_left (show (twistedHeight X.α).height (C.shift z p).val ∈ V
      from hz), C.equivariant E h] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (Circle.coe_ne_zero _))
  · intro hf p
    rw [C.section_row s E, hf, ite_self]

theorem section_stable (H : SourceHeight X) (R : StableSource X) (f : C.compactTests) :
    C.sectionClass s f ∈ stableKernel X.tests (sourceRows X R) ↔
      ∀ p : Regular X.α, (H.stable R).eval p (C.values (C.includeCompact f)) = 0 := by
  rw [← C.section_kernel s _ (C.stable_compatible H R)]
  exact Submodule.mem_iInf _

theorem section_germ (H : SourceHeight X) (f : C.compactTests) (c : H.Occupied)
    (hc : H.height c.val ∈ V) :
    ∀ᶠ i in classFilter H.parameter.index c.val, X.tests.eval i (C.sectionClass s f) =
      H.ordinary.eval i (C.values (C.includeCompact f)) := by
  filter_upwards [(H.loc.eventually_eq c.val).comap H.parameter.index] with i hi
  change H.height (H.parameter.index i) = H.height c.val at hi
  refine (C.section_row s H.ordinary f i).trans (ite_eq_left ?_)
  change (sourceChart X).ht i ∈ V
  rwa [H.factors, hi]

/-- Every geometric distribution on a selected fibre has exactly the
evaluation given by the corresponding height slice of the original test. -/
theorem section_fibre (H : SourceHeight X) (f : C.compactTests) (c : H.Occupied)
    (hc : H.height c.val ∈ V) (δ : Dist X.tests) (hd : δ ∈ (H.centre c).distributions) :
    δ (C.sectionClass s f) =
      δ (sourceComponent X (H.height c.val) (C.values (C.includeCompact f))) := by
  rw [GermCentre.distributions_eq, regularNear_singleton] at hd
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.mem_dualAnnihilator _).mp hd
  change ∀ᶠ i in classFilter H.parameter.index c.val, X.tests.eval i _ = 0
  filter_upwards [C.section_germ s H f c hc,
    H.ordinary.eventually_component (C.values (C.includeCompact f)) c.val] with i hi hi'
  rw [map_sub, hi]
  exact sub_eq_zero.mpr hi'.symm

variable (H : SourceHeight X) {Z J : Type} (T : TranslatedUnipotent X Z J)
  (c : Z → H.Occupied) (ht : ∀ z, T.centre z = H.centre (c z))
  (hv : ∀ z, H.height (c z).val ∈ V)

include ht hv in
theorem section_zero (f : C.compactTests) :
    f ∈ T.zeroSpace (C.sectionClass s) ↔
      ∀ z j, j ∈ T.par → (T.basis z j).val
        (sourceComponent X (H.height (c z).val) (C.values (C.includeCompact f))) = 0 := by
  rw [T.mem_zeroSpace]
  refine forall_congr' fun z => forall_congr' fun j => ?_
  have hd : (T.basis z j).val ∈ (H.centre (c z)).distributions := by
    rw [← ht]
    exact (T.basis z j).property
  rw [C.section_fibre s H f (c z) (hv z) _ hd]

include ht hv in
theorem section_doubleZero (f : C.compactTests) :
    f ∈ T.doubleZeroSpace (C.sectionClass s) ↔
      ∀ z, ∀ᶠ i in classFilter H.parameter.index (c z).val,
        H.ordinary.eval i (C.values (C.includeCompact f)) = 0 := by
  rw [T.mem_doubleZeroSpace]
  refine forall_congr' fun z => ?_
  rw [ht]
  exact Filter.eventually_congr ((C.section_germ s H f (c z) (hv z)).mono
    (fun _ h => iff_of_eq (congrArg (· = 0) h)))

end Langlands.Stabilization.Geometric.SourceCentre
