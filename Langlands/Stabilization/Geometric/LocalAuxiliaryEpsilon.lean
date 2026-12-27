import Langlands.Stabilization.Geometric.LocalAuxiliaryHeight
import Langlands.Stabilization.Geometric.LocalCompactModification

/-! # Gluing stable auxiliary germs and evaluating the almost compact result -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y V : StableSpace F}
  {B : Type} [AddCommGroup B] (H : AuxiliaryHeight Y B)

/-- Evaluate a geometric distribution by adding its values on the height slices. -/
def value (δ : Dist Y.tests) (u : H.orbital) : ℂ := ∑ᶠ y, δ (u.val y)

theorem eventually_slice (u : H.orbital) (c : H.fibres.T) :
    ∀ᶠ i in classFilter H.parameter.index c,
      Y.tests.eval i (u.val (H.height c)) = H.eval i u := by
  filter_upwards [(H.loc.eventually_eq c).comap H.parameter.index] with i hi
  change H.height (H.parameter.index i) = H.height c at hi
  rw [← hi]
  rfl

theorem wrong_height (u : H.orbital) {c : H.fibres.T} {δ : Dist Y.tests}
    (hd : δ ∈ geometricAt Y.tests (classFilter H.parameter.index c))
    (y : B) (hy : y ≠ H.height c) : δ (u.val y) = 0 := by
  classical
  apply (Submodule.mem_dualAnnihilator δ).mp hd
  change ∀ᶠ i in classFilter H.parameter.index c, Y.tests.eval i (u.val y) = 0
  filter_upwards [(H.loc.eventually_eq c).comap H.parameter.index] with i hi
  change H.height (H.parameter.index i) = H.height c at hi
  rw [H.eval_slice, ite_eq_right (hi ▸ hy.symm : H.height (H.parameter.index i) ≠ y)]

/-- Extending from individual classes to every stable geometric argument only
uses finite support in the semisimple parameter. -/
theorem value_eq (u : H.orbital) (l : Module.Dual ℂ (Dist Y.tests))
    (he : ∀ c, ∀ δ ∈ geometricAt Y.tests (classFilter H.parameter.index c),
      δ (u.val (H.height c)) = l δ) (δ : Dist Y.tests) (hd : δ ∈ stableGeom Y) :
    Function.HasFiniteSupport (fun y => δ (u.val y)) ∧ H.value δ u = l δ := by
  obtain ⟨S, hs, hS⟩ := geom_has_finite_support (rationalTwist Y.θ) Y.E.project H.parameter
    H.fibres.Q.value (fun _ => rfl) H.fibres.invariant hd
  rw [H.parameter.supported_eq_sum hs] at hS
  have hm : δ ∈ ⨆ c, geometricAt Y.tests (classFilter H.parameter.index c) :=
    (iSup_le fun c => iSup_le fun _ => le_iSup
      (fun c => geometricAt Y.tests (classFilter H.parameter.index c)) c) hS
  refine Submodule.iSup_induction (fun c => geometricAt Y.tests (classFilter H.parameter.index c))
    (motive := fun d => Function.HasFiniteSupport (fun y => d (u.val y)) ∧ H.value d u = l d)
    hm ?_ ?_ ?_
  · intro c d hd
    refine ⟨(finite_singleton (H.height c)).subset ?_, ?_⟩
    · intro y hy
      exact of_not_not fun hn => hy (H.wrong_height u hd y hn)
    · exact (finsum_eq_single (fun y => d (u.val y)) (H.height c) (H.wrong_height u hd)).trans
        (he c d hd)
  · simp [value, Function.HasFiniteSupport]
  · rintro d e ⟨hd, hd'⟩ ⟨he, he'⟩
    refine ⟨hd.add he, ?_⟩
    rw [map_add, ← hd', ← he']
    exact finsum_add_distrib hd he

variable [CharZero F] (A : TargetLevi V Y)
  (fin : ∀ c, FiniteDimensional ℂ (LocalTests Y.tests (regularNear Y.tests H.parameter.index {c})))
  (S : Submodule ℂ X.tests.Q) (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)

def centre (c : H.fibres.T) : AuxiliaryCentre Y := ⟨H.fibres, c, fin c⟩

/-- The remaining Shalika term on the common regular locus after cancellation. -/
def Expansion : Prop := ∀ (f : S) c, ∀ᶠ i in (H.centre fin c).common A,
    I (Y.tests.eval i) f.val = I ((H.centre fin c).projection (Y.tests.eval i)) f.val

/-- From regular agreement to evaluation on the full geometric space. -/
theorem extension (exp : H.Expansion A fin S I) (f : S) (u : H.orbital)
    (horb : ∀ i : A.W.up.regular, H.eval i.val u = I (Y.tests.eval i.val) f.val)
    (δ : Dist Y.tests) (hd : δ ∈ stableGeom Y) :
    Function.HasFiniteSupport (fun y => δ (u.val y)) ∧ H.value δ u = I δ f.val := by
  apply H.value_eq u ((Module.Dual.eval ℂ X.tests.Q f.val).comp I) _ δ hd
  intro c d hd'
  let D := H.centre fin c
  have hm : d ∈ D.distributions := by
    rw [D.distributions_eq, regularNear_singleton]
    exact hd'
  apply (D.singular_iff A I f.val (u.val (H.height c))).mpr _ _ hm
  have hs : ∀ᶠ i in D.common A, Y.tests.eval i (u.val (H.height c)) = H.eval i u := by
    apply Eventually.filter_mono inf_le_left
    rw [regularNear_singleton]
    exact H.eventually_slice u c
  have hr : ∀ᶠ i in D.common A, i ∈ A.W.up.regular :=
    (eventually_mem_set.mpr (mem_principal_self _)).filter_mono inf_le_right
  filter_upwards [hs, hr, exp f c] with i hi hir he
  exact hi.trans ((horb ⟨i, hir⟩).trans he)

variable (m : StableCompactModification A.W.up.regular S H.orbital (fun i => H.eval i.val))

/-- Restrict the common regular points before imposing the compact bound,
    for example to a section of the central action on heights. -/
theorem glue_compact_on {J : Type*} (r : J → A.W.up.regular) (exp : H.Expansion A fin S I)
    (row : ∀ f (i : A.W.up.regular), m.Sr f i = I (Y.tests.eval i.val) f.val)
    (adm : ∀ f, m.Admissible f)
    (bound : ∀ f, ∃ K : Set H.fibres.T, IsCompact K ∧
      ∀ i, m.Shat f (r i) ≠ 0 → H.parameter.index (r i).val ∈ K) (f : S) :
    ∃ e : Y.tests.Q, ∀ i,
      Y.tests.eval (r i).val e = I (Y.tests.eval (r i).val) f.val + H.eval (r i).val (m.θM f) := by
  have hb : ∃ K : Set H.fibres.T, IsCompact K ∧ ∀ i,
      I (Y.tests.eval (r i).val) f.val + H.eval (r i).val (m.θM f) ≠ 0 →
        H.parameter.index (r i).val ∈ K := by
    obtain ⟨K, hc, h⟩ := bound f
    refine ⟨K, hc, fun i hi => h i ?_⟩
    rw [← m.add_eval_θM (adm f) (r i), row]
    exact hi
  refine glueEvaluations (fun i => H.parameter.index (r i).val)
    (fun i => Y.tests.eval (r i).val) (fun {_} h => H.parameter.project h)
    (fun h x i _ => H.parameter.eval_project h x (r i).val) _ hb ?_
  intro c
  let D := H.centre fin c
  obtain ⟨e, -, he⟩ := D.exists_interpolant A I
  have hs : ∀ᶠ i in D.common A, Y.tests.eval i ((m.θM f).val (H.height c)) =
      H.eval i (m.θM f) := by
    apply Eventually.filter_mono inf_le_left
    rw [regularNear_singleton]
    exact H.eventually_slice (m.θM f) c
  have h : ∀ᶠ i in D.common A, Y.tests.eval i (e f.val + (m.θM f).val (H.height c)) =
      I (Y.tests.eval i) f.val + H.eval i (m.θM f) := by
    filter_upwards [he f.val, exp f c, hs] with i hi hx hy
    rw [map_add, hi, hx, hy]
  have h' := eventually_inf_principal.mp h
  rw [regularNear_singleton, classFilter, eventually_comap] at h'
  obtain ⟨U, hu, ho, hc⟩ := eventually_nhds_iff.mp h'
  exact ⟨U, hc, ho, _, fun i hi => hu _ hi (r i).val rfl (r i).property⟩

/-- The compact variant on all common regular points. -/
theorem glue_compact (exp : H.Expansion A fin S I)
    (row : ∀ f (i : A.W.up.regular), m.Sr f i = I (Y.tests.eval i.val) f.val)
    (adm : ∀ f, m.Admissible f)
    (bound : ∀ f, ∃ K : Set H.fibres.T, IsCompact K ∧
      ∀ i : A.W.up.regular, m.Shat f i ≠ 0 → H.parameter.index i.val ∈ K) (f : S) :
    ∃ e : Y.tests.Q, ∀ i : A.W.up.regular,
      Y.tests.eval i.val e = I (Y.tests.eval i.val) f.val + H.eval i.val (m.θM f) :=
  H.glue_compact_on A fin S I m id exp row adm bound f

/-- The compact and almost compact maps, their correction identity and
extension to every stable geometric distribution. -/
theorem exists_epsilon (exp : H.Expansion A fin S I)
    (row : ∀ f (i : A.W.up.regular), m.Sr f i = I (Y.tests.eval i.val) f.val)
    (adm : ∀ f, m.Admissible f)
    (bound : ∀ f, ∃ K : Set H.fibres.T, IsCompact K ∧
      ∀ i : A.W.up.regular, m.Shat f i ≠ 0 → H.parameter.index i.val ∈ K) :
    ∃ (e : S →ₗ[ℂ] Y.tests.Q) (ε : S →ₗ[ℂ] H.orbital),
      (∀ f, H.ofCompact (e f) = ε f + m.θM f) ∧
      (∀ f (i : A.W.up.regular), Y.tests.eval i.val (e f) = m.Shat f i) ∧
      (∀ f (i : A.W.up.regular), H.eval i.val (ε f) = I (Y.tests.eval i.val) f.val) ∧
      ∀ f (δ : Dist Y.tests), δ ∈ stableGeom Y →
        Function.HasFiniteSupport (fun y => δ ((ε f).val y)) ∧ H.value δ (ε f) = I δ f.val := by
  choose u hu using H.glue_compact A fin S I m exp row adm bound
  let e : S →ₗ[ℂ] Y.tests.Q :=
    { toFun := u
      map_add' := by
        intro f g
        apply StableRestriction.eq_of_eval A.W Y.s Y.coherent Y.central stableSeparation
        intro i
        change Y.tests.eval i.val (u (f + g)) = Y.tests.eval i.val (u f + u g)
        erw [map_add (Y.tests.eval i.val), hu (f + g) i, hu f i, hu g i, Submodule.coe_add,
          map_add (I (Y.tests.eval i.val)), map_add m.θM, map_add (H.eval i.val)]
        ring
      map_smul' := by
        intro a f
        apply StableRestriction.eq_of_eval A.W Y.s Y.coherent Y.central stableSeparation
        intro i
        change Y.tests.eval i.val (u (a • f)) = Y.tests.eval i.val (a • u f)
        erw [map_smul (Y.tests.eval i.val), hu (a • f) i, hu f i, Submodule.coe_smul,
          map_smul (I (Y.tests.eval i.val)), map_smul m.θM, map_smul (H.eval i.val), smul_add] }
  let ε := H.ofCompact.comp e - m.θM
  have he (f : S) (i : A.W.up.regular) : H.eval i.val (ε f) = I (Y.tests.eval i.val) f.val := by
    change H.eval i.val (H.ofCompact (u f) - m.θM f) = _
    erw [map_sub, H.eval_ofCompact i.val, hu f i, add_sub_cancel_right]
  refine ⟨e, ε, fun f => (sub_add_cancel _ _).symm, ?_, he, fun f => H.extension A fin S I exp f _ (he f)⟩
  intro f i
  rw [← m.add_eval_θM (adm f) i, row]
  exact hu f i


end Langlands.Stabilization.Geometric.AuxiliaryHeight
