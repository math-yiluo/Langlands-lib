import Langlands.Stabilization.Geometric.LocalSourceCentre
import Langlands.Stabilization.Geometric.LocalSourceInterpolation

/-! # Ordinary and principal stable maps on the local source Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  (C : SourceCentre M) (E : H.Evaluations)

/-- Quotient of almost compact central tests by all the ordinary or stable
regular rows, with the measure frame of the source space. -/
abbrev orbitals : Tests where
  Test := C.tests
  haar := M.tests.haar
  Index := Regular M.α
  orbital i := (E.eval i).comp C.values

theorem eval_classOf (g : C.tests) (i : Regular M.α) :
    (C.orbitals E).eval i ((C.orbitals E).classOf g) = E.eval i (C.values g) := rfl

/-- A compact distribution annihilating the row kernel acts on each
height component independently of the central representative. -/
def component (δ : E.dual) (y : HeightImage M.α) :
    (C.orbitals E).Q →ₗ[ℂ] ℂ :=
  (C.orbitals E).kernel.liftQ (δ.val.comp ((sourceComponent M y).comp C.values)) (by
    intro g hg
    apply (Submodule.mem_dualAnnihilator _).mp δ.property
    rw [Submodule.mem_iInf]
    intro i
    have hz : E.eval i (C.values g) = 0 := (Submodule.mem_iInf _).mp hg i
    change E.row i (sourceComponent M y (C.values g)) = 0
    rw [E.eval_component, hz, mul_zero])

def pairing (δ : E.dual) (u : (C.orbitals E).Q) : ℂ :=
  ∑ᶠ y, C.component E δ y u

theorem pairing_classOf (δ : E.dual) (g : C.tests) :
    C.pairing E δ ((C.orbitals E).classOf g) = value δ.val (C.values g) := rfl

def rowArgument (i : M.tests.Index) : E.dual :=
  ⟨E.row i, (Submodule.mem_dualAnnihilator _).mpr fun _ hx => (Submodule.mem_iInf _).mp hx i⟩

theorem row_geometric (i : M.tests.Index) : E.row i ∈ sourceGeom M := by
  let c : H.Occupied := ⟨H.parameter.index i, H.occupied i.val⟩
  have hm : E.row i ∈ (H.centre c).distributions := by
    rw [GermCentre.distributions_eq, regularNear_singleton]
    exact E.row_mem i
  exact hm.1

theorem pairing_row (i : M.tests.Index) (u : (C.orbitals E).Q) :
    C.pairing E (rowArgument E i) u = (C.orbitals E).eval i u := by
  classical
  obtain ⟨g, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
  change (∑ᶠ y, E.row i (sourceComponent M y (C.values g))) = E.eval i (C.values g)
  refine (finsum_eq_single _ (H.height (H.parameter.index i)) ?_).trans ?_
  · intro y hy
    rw [E.eval_component, point, ite_eq_right (Ne.symm hy), zero_mul]
  · rw [E.eval_component, point, ite_eq_left rfl, one_mul]

variable (L : SourceLevi X M)

/-- Common regular rows determine the full almost compact class. -/
theorem ext_regular (sep : E.Separates L) (u v : (C.orbitals E).Q)
    (h : ∀ i ∈ L.L.regular, (C.orbitals E).eval i u = (C.orbitals E).eval i v) :
    u = v := by
  obtain ⟨g, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
  obtain ⟨k, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective v
  apply (orbitalQuotient (C.orbitals E)).2
  intro i
  let y := H.height (H.parameter.index i)
  have hz := sep (sourceComponent M y (C.values g - C.values k)) (by
    intro j hj
    erw [E.eval_component, map_sub, sub_eq_zero.mpr (show E.eval j (C.values g) =
      E.eval j (C.values k) from h j hj), mul_zero]) i
  erw [E.eval_component, point, ite_eq_left rfl, one_mul, map_sub, sub_eq_zero] at hz
  exact hz

variable {A : Type*} [AddCommGroup A] [Module ℂ A]
  (I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A) (θ : A →ₗ[ℂ] C.tests)
  {T : Set (HeightImage M.α)}

/-- Support of the compact modification on the chosen height section. -/
def SectionBound (T : Set (HeightImage M.α)) : Prop :=
  ∀ f : A, ∃ K : Set H.param.T, IsCompact K ∧
    (∀ c ∈ K, (H.param.fibre c).Nonempty) ∧ ∀ i ∈ L.L.regular,
    (twistedHeight M.α).height i.val ∈ T →
    I (E.row i) f + E.eval i (C.values (θ f)) ≠ 0 → H.parameter.index i ∈ K

theorem compact_for_test (h : C.Compatible E)
    (t : HeightSection (twistedHeight M.α) C.Z T) (hg : E.Germs L I)
    (bound : C.SectionBound E L I θ T) (f : A)
    (he : C.RegularData L.L.regular (fun p => I (E.row p) f)) :
    ∃ g : C.compactTests, ∀ p ∈ L.L.regular,
      E.eval p (C.values (C.includeCompact g)) = I (E.row p) f + E.eval p (C.values (θ f)) := by
  let J := {i : L.L.regular // (twistedHeight M.α).height i.val.val ∈ T}
  obtain ⟨K, hk, ho, hb⟩ := bound f
  obtain ⟨y, hy⟩ := E.glue L I (fun j : J => j.val) hg f (C.values (θ f))
    ⟨K, hk, ho, fun j => hb _ j.val.property j.property⟩
  refine C.realize_compact E h t ⟨he.shift_mem, ?_⟩ y
    (fun p hp hu => hy ⟨⟨p, hp⟩, hu⟩)
  intro z p hp
  rw [he.law z p hp, C.equivariant E h, mul_add]

private theorem linear_choice {B D : Type*} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D] (q : B →ₗ[ℂ] D) (a : A →ₗ[ℂ] D)
    (ha : ∀ f, a f ∈ LinearMap.range q) :
    ∃ k : A →ₗ[ℂ] B, ∀ f, q (k f) = a f := by
  obtain ⟨j, hj⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  exact ⟨j.comp (a.codRestrict _ ha), fun f =>
    congrArg Subtype.val (LinearMap.congr_fun hj ⟨a f, ha f⟩)⟩

set_option maxHeartbeats 600000 in
/-- Choose compact representatives linearly by splitting the map to common
regular rows on its image. -/
theorem compact_linear (h : C.Compatible E)
    (t : HeightSection (twistedHeight M.α) C.Z T) (hg : E.Germs L I)
    (bound : C.SectionBound E L I θ T)
    (he : ∀ f, C.RegularData L.L.regular (fun p => I (E.row p) f)) :
    ∃ k : A →ₗ[ℂ] C.compactTests, ∀ f p, p ∈ L.L.regular →
      E.eval p (C.values (C.includeCompact (k f))) =
        I (E.row p) f + E.eval p (C.values (θ f)) := by
  let q : C.compactTests →ₗ[ℂ] (L.L.regular → ℂ) :=
    LinearMap.pi fun p => (E.eval p.val).comp (C.values.comp C.includeCompact)
  let a : A →ₗ[ℂ] (L.L.regular → ℂ) :=
    LinearMap.pi fun p => I (E.row p.val) + (E.eval p.val).comp (C.values.comp θ)
  have ha (f : A) : a f ∈ LinearMap.range q := by
    obtain ⟨g, hv⟩ := C.compact_for_test E L I θ h t hg bound f (he f)
    exact ⟨g, funext fun p => hv _ p.property⟩
  obtain ⟨k, hk⟩ := linear_choice (B := C.compactTests) (D := L.L.regular → ℂ) q a ha
  exact ⟨k, fun f p hp => congrFun (hk f) ⟨p, hp⟩⟩

private def difference {B : Type*} [AddCommGroup B] [Module ℂ B]
    (f g : A →ₗ[ℂ] B) : A →ₗ[ℂ] B := f - g

set_option maxHeartbeats 600000 in
/-- Interpolation at all geometric arguments, with a linear compact variant
and a unique uncorrected orbital class for each test. -/
theorem exists_epsilon (h : C.Compatible E) (sep : E.Separates L)
    (t : HeightSection (twistedHeight M.α) C.Z T) (hg : E.Germs L I)
    (bound : C.SectionBound E L I θ T)
    (he : ∀ f, C.RegularData L.L.regular (fun p => I (E.row p) f)) :
    ∃ (ε : A →ₗ[ℂ] (C.orbitals E).Q) (k : A →ₗ[ℂ] C.compactTests),
      (∀ f, ε f + (C.orbitals E).classOf (θ f) =
        (C.orbitals E).classOf (C.includeCompact (k f))) ∧
      (∀ f (u : (C.orbitals E).Q), u = ε f ↔
        ∀ p ∈ L.L.regular, (C.orbitals E).eval p u = I (E.row p) f) ∧
      ∀ f (δ : E.dual), δ.val ∈ sourceGeom M →
        Function.HasFiniteSupport (fun y => C.component E δ y (ε f)) ∧
          C.pairing E δ (ε f) = I δ.val f := by
  obtain ⟨k, hk⟩ := C.compact_linear E L I θ h t hg bound he
  let e := difference (A := A) (B := C.tests) (C.includeCompact.comp k) θ
  have hs (f : A) : e f + θ f = C.includeCompact (k f) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact sub_add_cancel ((C.includeCompact (k f)).val.val x) ((θ f).val.val x)
  have hr (f : A) (p) (hp : p ∈ L.L.regular) : E.eval p (C.values (e f)) = I (E.row p) f := by
    apply add_right_cancel (b := E.eval p (C.values (θ f)))
    erw [← hk f p hp, ← map_add, ← map_add, hs f]
  refine ⟨(C.orbitals E).classOf.comp e, k, ?_, ?_, ?_⟩
  · intro f
    change (C.orbitals E).classOf (e f) + _ = _
    erw [← map_add, hs f]
  · intro f u
    exact ⟨fun hu => hu.symm ▸ hr f, fun hv => C.ext_regular E L sep _ _
      (fun p hp => (hv p hp).trans (hr f p hp).symm)⟩
  · intro f δ hd
    exact E.extend L I sep hg f (C.values (e f)) (hr f) hd δ.property

end Langlands.Stabilization.Geometric.SourceCentre
