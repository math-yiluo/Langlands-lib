import Langlands.Stabilization.Geometric.LocalAuxiliaryCompact
import Langlands.Stabilization.Geometric.LocalDenseGerms
import Langlands.Stabilization.Local.StableSupportProof

/-! # Compact correction and stable almost compact interpolation with full central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

universe u v w s k

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open AlgebraicGeometry.PointTopology
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) R}
  (C : FullCentre Y) (h : H.FullHeight D) (Ω : Set (Regular Y.φ))
  (S : Submodule ℂ X.tests.Q) (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)
  (m : StableCompactModification Ω S H.orbital (fun i => H.eval i.val))
  {T : Set B}

/-- A compact bound on the parameters of the nonzero supplementary values
    over the specified heights. -/
def SectionBound (T : Set B) : Prop := ∀ f, ∃ K : Set H.fibres.T, IsCompact K ∧
  ∀ i : Ω, H.height (H.parameter.index i.val) ∈ T →
    m.Shat f i ≠ 0 → H.parameter.index i.val ∈ K

include h in
omit [CharZero F] in
/-- On a section, a compact bound modulo the whole centre becomes a compact
    bound in the stable parameters. A kernel translate corrects the full
    height without changing the parameter. -/
theorem compact_parameters (hc : C.CompactFibres D) (t : HeightSection H.chart C.lifts T)
    {K : Set (rationalPoints Y.J)} (hk : IsCompact K) :
    ∃ L : Set H.fibres.T, IsCompact L ∧
      ∀ b ∈ H.parameter.point '' ((C.lifts : Set _) * K), H.height b ∈ T → b ∈ L := by
  have hsel (b) (hb : b ∈ H.chart.height '' K) :
      ∃ z : C.lifts, b + H.chart.linear (Additive.ofMul z.val) ∈ T := by
    obtain ⟨x, _, rfl⟩ := hb
    obtain ⟨z, hz⟩ := t.covers x
    exact ⟨z, by rwa [← height_mul_left]⟩
  choose! w hw using hsel
  let Rw := fun b => (C.lifts : Set (rationalPoints Y.J)) ∩
    (fun x => D.linear (Additive.ofMul x)) ⁻¹' {D.linear (Additive.ofMul (w b).val)}
  let U := ⋃ b ∈ H.chart.height '' K, Rw b
  have hu : IsCompact U := (finite_height_image H.chart hk).isCompact_biUnion fun _ _ => hc _
  have hp : Continuous H.parameter.point :=
    H.fibres.Q.continuous.comp (continuous_rationalPointMap F Y.E.π.hom.hom)
  refine ⟨H.parameter.point '' (U * K), (hu.mul hk).image hp, ?_⟩
  rintro _ ⟨_, ⟨a, ha, x, hx, rfl⟩, rfl⟩ hb
  let z : C.lifts := ⟨a, ha⟩
  let v := w (H.chart.height x)
  have hx' : H.chart.height x ∈ H.chart.height '' K := mem_image_of_mem _ hx
  have ht : H.chart.height (v.val * x) ∈ T := by
    rw [height_mul_left]
    exact hw _ hx'
  have hz : H.chart.height (a * x) ∈ T := by rw [H.factors]; exact hb
  have eq : H.chart.height (a * x) = H.chart.height (v.val * x) := by
    have e := t.unique _ ht (z * v⁻¹) (by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
      exact hz)
    rwa [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] at e
  obtain ⟨c, hfull⟩ := (h.same _ _).mp eq
  have hker : Y.E.includeCenter c ∈ Y.E.project.ker := by
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  have hl : Y.E.includeCenter c ∈ C.lifts := by
    change Y.E.project (Y.E.includeCenter c) ∈ C.Z
    rw [MonoidHom.mem_ker.mp hker]
    exact C.Z.one_mem
  have hmem : Y.E.includeCenter c * a ∈ U := by
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hx', C.lifts.mul_mem hl ha, ?_⟩⟩
    rw [← mul_assoc, height_mul_left, height_mul_left] at hfull
    exact add_left_cancel hfull
  refine ⟨_, ⟨_, hmem, x, hx, rfl⟩, ?_⟩
  change H.fibres.Q.value (Y.E.project (Y.E.includeCenter c * a * x)) =
    H.fibres.Q.value (Y.E.project (a * x))
  rw [mul_assoc, map_mul, MonoidHom.mem_ker.mp hker, one_mul]

include h in
omit [CharZero F] in
theorem sectionBound_of_support (hc : C.CompactFibres D) (t : HeightSection H.chart C.lifts T)
    (hs : ∀ f, ∃ K : Set (rationalPoints Y.J), IsCompact K ∧ ∀ i : Ω,
      m.Shat f i ≠ 0 → H.parameter.index i.val ∈ H.parameter.point '' ((C.lifts : Set _) * K)) :
    SectionBound Ω S m T := by
  intro f
  obtain ⟨K, hk, hb⟩ := hs f
  obtain ⟨L, hl, hv⟩ := C.compact_parameters h hc t hk
  exact ⟨L, hl, fun i ht hn => hv _ (hb i hn) ht⟩

include h in
omit [CharZero F] in
/-- Pass support of the weighted orbital integrals through the compact
    recursion and stable subtraction before restricting to a section. -/
theorem sectionBound_of_recursion (hc : C.CompactFibres D) (t : HeightSection H.chart C.lifts T)
    {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {U V' : Λ → Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (P : CompactSystem U) (R' : StableSystem.{u,v,w,s,k} U V' W)
    (J : Ω → ∀ G, (U G).Test →ₗ[ℂ] ℂ)
    (cI : Ω → CompactSystem.Row U ℂ)
    (hr : ∀ i, P.Recursion (J i) (cI i))
    (supp : Ω → Set (rationalPoints Y.J))
    (hs : ∀ i, ∀ x ∈ supp i, H.parameter.point x = H.parameter.index i.val)
    (hb : ∀ G, SupportedOnCompact C.lifts supp fun i f => J i G f)
    (G : Λ) (test : S → (U G).Q)
    (he : ∀ f i, m.Shat f i = R'.stableIntegral (cI i) G (test f)) :
    SectionBound Ω S m T := by
  have hi := CompactSystem.support P C.lifts supp J cI hr hb
  have hv := (StableSystem.stableSupport R' C.lifts supp cI hi G).1
  apply C.sectionBound_of_support h Ω S m hc t
  intro f
  obtain ⟨K, hk, hK⟩ := hv (test f)
  refine ⟨K, hk, fun i hn => ?_⟩
  have hd : ¬Disjoint (supp i) (saturation C.lifts K) := fun dis => hn ((he f i).trans (hK i dis))
  obtain ⟨x, hx, z, y, hy, heq⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨x, ⟨z.val, z.property, y, hy, heq.symm⟩, hs i x hx⟩

variable [TotallyDisconnectedSpace (rationalPoints Y.J)]

theorem compact_correction (smooth : IsLocallyConstant C.ζ) (hc : C.CompactFibres D)
    (t : HeightSection H.chart C.lifts T) (exp : H.GermsOn S I Ω)
    (row : ∀ f (i : Ω), m.Sr f i = I (Y.tests.eval i.val) f.val)
    (adm : ∀ f, m.Admissible f) (bound : SectionBound Ω S m T)
    (reg : ∀ f : S, C.RegularData Ω (fun p => I (Y.tests.eval p) f.val))
    (theta : ∀ f, m.θM f ∈ C.orbital h) (f : S) :
    ∃ u ∈ C.compactOrbital h, ∀ i : Ω,
      H.eval i.val u = I (Y.tests.eval i.val) f.val + H.eval i.val (m.θM f) := by
  let J := {i : Ω // H.height (H.parameter.index i.val) ∈ T}
  have hb : ∃ K : Set H.fibres.T, IsCompact K ∧ ∀ i : J,
      I (Y.tests.eval i.val.val) f.val + H.eval i.val.val (m.θM f) ≠ 0 →
        H.parameter.index i.val.val ∈ K := by
    obtain ⟨K, hk, hs⟩ := bound f
    refine ⟨K, hk, fun i hi => hs i.val i.property ?_⟩
    rwa [← m.add_eval_θM (adm f) i.val, row]
  obtain ⟨y, hy⟩ := H.glue_on S I exp f (m.θM f) (fun i : J => i.val) hb
  let E := fun p : Regular Y.φ => I (Y.tests.eval p) f.val + H.eval p (m.θM f)
  have he : C.RegularData Ω E := by
    refine ⟨(reg f).shift_mem, fun z p hp => ?_⟩
    have hθ := C.equivariant h ⟨m.θM f, theta f⟩ z p
    exact (congrArg₂ (· + ·) ((reg f).law z p hp) hθ).trans (mul_add _ _ _).symm
  have hy' : ∀ p ∈ Ω, H.chart.height p.val ∈ T → Y.tests.eval p y = E p := by
    intro p hp hT
    exact hy ⟨⟨p, hp⟩, by rw [H.factors] at hT; exact hT⟩
  obtain ⟨u, hu, hv⟩ := C.realize_compact h smooth hc t he y hy'
  exact ⟨u, hu, fun i => hv i.val i.property⟩

/-- The linear compact correction and the almost compact map both have
    full central representatives. The identity for the latter extends
    to all stable geometric distributions. -/
theorem exists_epsilon (sep : Separates Y Ω) (smooth : IsLocallyConstant C.ζ) (hc : C.CompactFibres D)
    (t : HeightSection H.chart C.lifts T) (exp : H.GermsOn S I Ω)
    (row : ∀ f (i : Ω), m.Sr f i = I (Y.tests.eval i.val) f.val)
    (adm : ∀ f, m.Admissible f) (bound : SectionBound Ω S m T)
    (reg : ∀ f : S, C.RegularData Ω (fun p => I (Y.tests.eval p) f.val))
    (theta : ∀ f, m.θM f ∈ C.orbital h) :
    ∃ (e : S →ₗ[ℂ] C.compactOrbital h) (ε : S →ₗ[ℂ] C.orbital h),
      (∀ f, (e f).val = (ε f).val + m.θM f) ∧
      (∀ f (i : Ω), H.eval i.val (e f).val = m.Shat f i) ∧
      (∀ f (i : Ω), H.eval i.val (ε f).val = I (Y.tests.eval i.val) f.val) ∧
      ∀ f (δ : Dist Y.tests), δ ∈ stableGeom Y →
        Function.HasFiniteSupport (fun y => δ ((ε f).val.val y)) ∧
          H.value δ (ε f).val = I δ f.val := by
  choose u hu hv using C.compact_correction h Ω S I m smooth hc t exp row adm bound reg theta
  let a : S →ₗ[ℂ] H.orbital :=
    { toFun := u
      map_add' := by
        intro f g
        apply H.ext_of_separates sep
        intro i
        erw [map_add (H.eval i.val), hv (f + g) i, hv f i, hv g i, Submodule.coe_add,
          map_add (I (Y.tests.eval i.val)), map_add m.θM, map_add (H.eval i.val)]
        ring
      map_smul' := by
        intro a f
        apply H.ext_of_separates sep
        intro i
        erw [map_smul (H.eval i.val), hv (a • f) i, hv f i, Submodule.coe_smul,
          map_smul (I (Y.tests.eval i.val)), map_smul m.θM, map_smul (H.eval i.val), smul_add]
        rfl }
  let e := a.codRestrict (C.compactOrbital h) hu
  let ε := (a - m.θM).codRestrict (C.orbital h) fun f =>
    (C.orbital h).sub_mem (C.compactOrbital_le h (hu f)) (theta f)
  have he (f : S) (i : Ω) : H.eval i.val (ε f).val = I (Y.tests.eval i.val) f.val := by
    change H.eval i.val (u f - m.θM f) = _
    rw [map_sub, hv f i, add_sub_cancel_right]
  refine ⟨e, ε, fun f => (sub_add_cancel _ _).symm, ?_, he,
    fun f => H.extend_on S I sep exp f _ (he f)⟩
  intro f i
  rw [← m.add_eval_θM (adm f) i, row]
  exact hv f i

end Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre
