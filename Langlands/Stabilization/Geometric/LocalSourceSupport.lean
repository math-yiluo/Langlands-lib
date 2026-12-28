import Langlands.Stabilization.Geometric.LocalSourceEpsilon
import Langlands.Stabilization.Geometric.LocalCompactModification
import Langlands.Stabilization.Local.StableSupportProof

/-! # Compact support on a section of the source Levi heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (H : SourceHeight M)
  (C : SourceCentre M) (L : SourceLevi X M) {T : Set (HeightImage M.α)}
  {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- The locus over the parameter of a common regular point at the same
height. It suffices that this contain the supports used in the compact recursion. -/
def locus (i : L.L.regular) : Set (rationalPoints M.G) :=
  {x | H.param.P.value x = H.parameter.index i.val ∧
    (twistedHeight M.α).height x = (twistedHeight M.α).height i.val.val}

/-- On a height section only finitely many central heights can translate
a fixed compact set to points of that section. -/
theorem compact_section (t : HeightSection (twistedHeight M.α) C.Z T)
    {K : Set (rationalPoints M.G)} (hk : IsCompact K) :
    ∃ U : Set (rationalPoints M.G), IsCompact U ∧
      ∀ x ∈ saturation C.Z K, (twistedHeight M.α).height x ∈ T → x ∈ U := by
  let D := twistedHeight M.α
  have hsel (b) (hb : b ∈ D.height '' K) : ∃ z : C.Z,
      b + D.linear (Additive.ofMul z.val) ∈ T := by
    obtain ⟨x, _, rfl⟩ := hb
    obtain ⟨z, hz⟩ := t.covers x
    exact ⟨z, by rwa [← height_mul_left]⟩
  choose! w hw using hsel
  let V := fun b => (C.Z : Set (rationalPoints M.G)) ∩
    (fun x => D.linear (Additive.ofMul x)) ⁻¹' {D.linear (Additive.ofMul (w b).val)}
  let U := ⋃ b ∈ D.height '' K, V b
  have hu : IsCompact U := (finite_height_image D hk).isCompact_biUnion fun _ _ => C.compact _
  refine ⟨U * K, hu.mul hk, ?_⟩
  rintro _ ⟨z, x, hx, rfl⟩ hz
  change D.height (z.val * x) ∈ T at hz
  have hb : D.height x ∈ D.height '' K := mem_image_of_mem _ hx
  let v := w (D.height x)
  have hv : D.height (v.val * x) ∈ T := by
    rw [height_mul_left]
    exact hw _ hb
  have he : D.height (z.val * x) = D.height (v.val * x) := by
    have h := t.unique _ hv (z * v⁻¹) (by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
      exact hz)
    rwa [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] at h
  rw [height_mul_left, height_mul_left] at he
  exact ⟨z.val, mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hb, z.property, add_left_cancel he⟩⟩,
    x, hx, rfl⟩

theorem bound_of_compact (E : H.Evaluations) (I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A)
    (θ : A →ₗ[ℂ] C.tests) (t : HeightSection (twistedHeight M.α) C.Z T)
    (b : L.L.regular → A → ℂ) (hs : SupportedOnCompact C.Z (locus H L) b)
    (he : ∀ f (i : L.L.regular),
      I (E.row i.val) f + E.eval i.val (C.values (θ f)) = b i f) :
    C.SectionBound E L I θ T := by
  intro f
  obtain ⟨K, hk, hK⟩ := hs f
  obtain ⟨U, hu, hU⟩ := C.compact_section t hk
  refine ⟨H.param.P.value '' U, hu.image H.param.P.continuous, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact H.occupied x
  · intro p hp ht hn
    have hd : ¬Disjoint (locus H L ⟨p, hp⟩) (saturation C.Z K) :=
      fun h => hn ((he f ⟨p, hp⟩).trans (hK _ h))
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hd
    exact ⟨x, hU x hx' (hx.2.symm ▸ ht), hx.1⟩

variable [CharZero F] {t : LocalTriplet X} (q : A →ₗ[ℂ] X.tests.Q)

/-- Apply the ordinary compact modification on the common regular points. -/
theorem ordinary_bound (a : ComparisonInputs t L)
    (s : HeightSection (twistedHeight M.α) C.Z T)
    (m : OrdinaryCompactModification L.L.regular A C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = a.invariant.integral (M.tests.eval p.val) (q f))
    (he : ∀ f p, m.IE f p = a.E.integral a.stable (M.tests.eval p.val) (q f))
    (bo : SupportedOnCompact C.Z (locus H L) fun i f => m.Ihat f i)
    (be : SupportedOnCompact C.Z (locus H L) fun i f => m.IhatE f i) :
    C.SectionBound H.ordinary L (q.dualMap.comp (weightedDefect a)) m.correction T := by
  refine C.bound_of_compact H L H.ordinary _ _ s (fun i f => m.supplementary f i) ?_ ?_
  · intro f
    obtain ⟨K, hk, hK⟩ := bo f
    obtain ⟨U, hu, hU⟩ := be f
    refine ⟨K ∪ U, hk.union hu, fun i hi => ?_⟩
    exact sub_eq_zero.mpr ((hU i (hi.mono_right (saturation_mono _ subset_union_right))).trans
      (hK i (hi.mono_right (saturation_mono _ subset_union_left))).symm)
  · intro f i
    have h := m.add_eval_correction f i
    rw [he, ho] at h
    exact h

/-- Apply the principal compact modification to unstable tests. -/
theorem principal_bound (S : StableInputs t L) (B : LocalSystemB X)
    (s : HeightSection (twistedHeight M.α) C.Z T)
    (m : StableCompactModification L.L.regular A C.tests
      (fun p => (C.orbitals (H.stable S.levi)).orbital p.val))
    (hr : ∀ f p, m.Sr f p =
      S.integral B (stableRow M.tests (sourceRows M S.levi) p.val) (q f))
    (hu : ∀ f, q f ∈ stableKernel X.tests (sourceRows X S.ambient))
    (hs : ∀ f, q f ∈ stableKernel X.tests (sourceRows X S.ambient) → m.stab f = 0)
    (hb : SupportedOnCompact C.Z (locus H L) fun i f => m.Shat f i) :
    C.SectionBound (H.stable S.levi) L (q.dualMap.comp (S.integral B)) m.θM T := by
  refine C.bound_of_compact H L (H.stable S.levi) _ _ s _ hb ?_
  intro f i
  have h := m.add_eval_θM (f := f) (fun _ _ _ => hs f (hu f)) i
  rw [hr] at h
  exact h

end Langlands.Stabilization.Geometric.SourceCentre
