import Langlands.Stabilization.Geometric.LocalAuxiliaryEpsilon
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

/-! Detecting stable orbital germs on a restricted set of regular points. -/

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
  {J : Set (Regular Y.φ)}

/-- Separation on the stable orbital quotient by the specified points. -/
def Separates (Y : StableSpace F) (J : Set (Regular Y.φ)) : Prop :=
  ∀ x y : Y.tests.Q, (∀ p ∈ J, Y.tests.eval p x = Y.tests.eval p y) → x = y

theorem separates_of_dense [CharZero F] (hd : Dense J) : Separates Y J :=
  fun _ _ he => Stable.eq_of_dense Y.s stableLocal Y.coherent Y.tori hd he

theorem separates_common [CharZero F] (A : TargetLevi V Y) : Separates Y A.W.up.regular :=
  fun _ _ he => StableRestriction.eq_of_eval A.W Y.s Y.coherent Y.central stableSeparation
    fun p => he p.val p.property

theorem ext_of_separates (sep : Separates Y J) {u v : H.orbital}
    (he : ∀ i : J, H.eval i.val u = H.eval i.val v) : u = v := by
  classical
  apply Subtype.ext
  funext b
  apply sep
  intro i hi
  rw [H.eval_slice u b i, H.eval_slice v b i, he ⟨i, hi⟩]

/-- Equality near a single parameter on the separating set implies
    equality on every distribution supported over that parameter. -/
theorem germ_eq (sep : Separates Y J) (c : H.fibres.T) {x y : Y.tests.Q}
    (he : ∀ᶠ p in classFilter H.parameter.index c, p ∈ J → Y.tests.eval p x = Y.tests.eval p y)
    (δ : Dist Y.tests) (hd : δ ∈ geometricAt Y.tests (classFilter H.parameter.index c)) :
    δ x = δ y := by
  classical
  obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp he)
  obtain ⟨U, hu, hcu, huw⟩ := exists_isClopen_mem_of_isOpen ho hc
  have cut : H.parameter.project hu x = H.parameter.project hu y := by
    apply sep
    intro p hp
    rw [H.parameter.eval_project hu x p, H.parameter.eval_project hu y p]
    split
    · next hi => exact hw (huw hi) p rfl hp
    · rfl
  have hz : x - y ∈ vanishing Y.tests (classFilter H.parameter.index c) := by
    change ∀ᶠ p in classFilter H.parameter.index c, Y.tests.eval p (x - y) = 0
    apply eventually_comap.mpr
    filter_upwards [hu.isOpen.mem_nhds hcu] with a ha p hp
    have eq := congrArg (Y.tests.eval p) cut
    have h : H.parameter.index p ∈ U := hp ▸ ha
    rw [H.parameter.eval_project, H.parameter.eval_project, ite_eq_left h, ite_eq_left h] at eq
    rw [map_sub, eq, sub_self]
  have z := (Submodule.mem_dualAnnihilator δ).mp hd _ hz
  rwa [map_sub, sub_eq_zero] at z

variable (S : Submodule ℂ X.tests.Q) (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)

/-- Each parameter admits a representative with the prescribed singular
    values and with regular agreement near it on `J`. -/
def GermsOn (J : Set (Regular Y.φ)) : Prop :=
  ∀ (f : S) c, ∃ u : Y.tests.Q,
    (∀ δ ∈ geometricAt Y.tests (classFilter H.parameter.index c), δ u = I δ f.val) ∧
    ∀ᶠ p in classFilter H.parameter.index c, p ∈ J → Y.tests.eval p u = I (Y.tests.eval p) f.val

theorem germsOn_of_expansion [CharZero F] (A : TargetLevi V Y)
    (fin : ∀ c, FiniteDimensional ℂ (LocalTests Y.tests (regularNear Y.tests H.parameter.index {c})))
    (exp : H.Expansion A fin S I) : H.GermsOn S I A.W.up.regular := by
  intro f c
  let D := H.centre fin c
  obtain ⟨a, ha, hr⟩ := D.exists_interpolant A I
  refine ⟨a f.val, fun δ hd => ha f.val δ ?_, ?_⟩
  · rwa [D.distributions_eq, regularNear_singleton]
  · have h : ∀ᶠ p in D.common A, Y.tests.eval p (a f.val) = I (Y.tests.eval p) f.val := by
      filter_upwards [hr f.val, exp f c] with p hp he
      exact hp.trans he.symm
    have he := eventually_inf_principal.mp h
    rw [regularNear_singleton] at he
    exact he

/-- Compare the representative at the original parameter with the
    one at each nearby parameter. This recovers all regular values. -/
theorem germsOn_univ (sep : Separates Y J) (g : H.GermsOn S I J) :
    H.GermsOn S I univ := by
  intro f c
  obtain ⟨x, hx, he⟩ := g f c
  obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp he)
  refine ⟨x, hx, eventually_comap.mpr ?_⟩
  filter_upwards [ho.mem_nhds hc] with a ha p hp _
  obtain ⟨y, hy, hr⟩ := g f a
  have eq : ∀ᶠ q in classFilter H.parameter.index a, q ∈ J → Y.tests.eval q x = Y.tests.eval q y := by
    filter_upwards [hr, (eventually_mem_set.mpr (ho.mem_nhds ha)).comap H.parameter.index]
      with q hq hW hJ
    exact (hw hW q rfl hJ).trans (hq hJ).symm
  have hd : Y.tests.eval p ∈ geometricAt Y.tests (classFilter H.parameter.index a) :=
    hp ▸ eval_mem_geometricAt (q := H.parameter.index) p
  exact (H.germ_eq sep a eq _ hd).trans (hy _ hd)

theorem extend_on (sep : Separates Y J) (g : H.GermsOn S I J) (f : S) (u : H.orbital)
    (horb : ∀ p : J, H.eval p.val u = I (Y.tests.eval p.val) f.val)
    (δ : Dist Y.tests) (hd : δ ∈ stableGeom Y) :
    Function.HasFiniteSupport (fun b => δ (u.val b)) ∧ H.value δ u = I δ f.val := by
  apply H.value_eq u ((Module.Dual.eval ℂ X.tests.Q f.val).comp I) _ δ hd
  intro c d h
  obtain ⟨x, hx, he⟩ := g f c
  refine (H.germ_eq sep c ?_ d h).trans (hx _ h)
  filter_upwards [H.eventually_slice u c, he] with p hp hv hJ
  exact hp.trans ((horb ⟨p, hJ⟩).trans (hv hJ).symm)

/-- Patch the sum with a correction on any subset of the regular rows
    where that sum has a compact bound in the parameter space. -/
theorem glue_on (g : H.GermsOn S I J) (f : S) (θ : H.orbital)
    {K : Type*} (r : K → J) (bound : ∃ U : Set H.fibres.T, IsCompact U ∧
      ∀ k, I (Y.tests.eval (r k).val) f.val + H.eval (r k).val θ ≠ 0 →
        H.parameter.index (r k).val ∈ U) :
    ∃ y : Y.tests.Q, ∀ k, Y.tests.eval (r k).val y =
      I (Y.tests.eval (r k).val) f.val + H.eval (r k).val θ := by
  refine glueEvaluations (fun k => H.parameter.index (r k).val)
    (fun k => Y.tests.eval (r k).val) (fun {_} h => H.parameter.project h)
    (fun h x k _ => H.parameter.eval_project h x (r k).val) _ bound ?_
  intro c
  obtain ⟨x, -, he⟩ := g f c
  have sum : ∀ᶠ p in classFilter H.parameter.index c, p ∈ J →
      Y.tests.eval p (x + θ.val (H.height c)) = I (Y.tests.eval p) f.val + H.eval p θ := by
    filter_upwards [he, H.eventually_slice θ c] with p hp ht hJ
    rw [map_add, hp hJ, ht]
  obtain ⟨U, hu, ho, hc⟩ := eventually_nhds_iff.mp (eventually_comap.mp sum)
  exact ⟨U, hc, ho, _, fun k hk => hu _ hk (r k).val rfl (r k).property⟩

end Langlands.Stabilization.Geometric.AuxiliaryHeight
