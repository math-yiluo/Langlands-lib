import Langlands.Stabilization.Geometric.LocalStablePairing

/-! # Auxiliary stable values with a different compact input at each height -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {B : Type} [AddCommGroup B] (H : AuxiliaryHeight Y B)

/-- Restrict the argument to one height by duality against the clopen cut. -/
def heightPart (b : B) : Module.End ℂ (Dist Y.tests) :=
  (H.parameter.project (H.loc.isClopen_fiber b)).dualMap

theorem heightPart_at {c : H.fibres.T} {δ : Dist Y.tests}
    (hd : δ ∈ geometricAt Y.tests (classFilter H.parameter.index c))
    (b : B) [Decidable (b = H.height c)] :
    H.heightPart b δ = if b = H.height c then δ else 0 := by
  classical
  split
  · next h =>
    subst b
    apply LinearMap.ext
    intro x
    change δ ((H.ofCompact x).val (H.height c)) = δ x
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.mem_dualAnnihilator δ).mp hd
    change ∀ᶠ i in classFilter H.parameter.index c, Y.tests.eval i _ = 0
    filter_upwards [H.eventually_slice (H.ofCompact x) c] with i hi
    rw [map_sub, hi, eval_ofCompact, sub_self]
  · next h =>
    exact LinearMap.ext fun x => H.wrong_height (H.ofCompact x) hd b h

theorem supported_parts (δ : stableGeom Y) :
    δ.val ∈ ⨆ c, geometricAt Y.tests (classFilter H.parameter.index c) := by
  obtain ⟨S, hs, hS⟩ := geom_has_finite_support (rationalTwist Y.θ) Y.E.project H.parameter
    H.fibres.Q.value (fun _ => rfl) H.fibres.invariant δ.property
  rw [H.parameter.supported_eq_sum hs] at hS
  exact (iSup_le fun c => iSup_le fun _ => le_iSup
    (fun c => geometricAt Y.tests (classFilter H.parameter.index c)) c) hS

theorem heightPart_mem (δ : stableGeom Y) (b : B) :
    H.heightPart b δ.val ∈ stableGeom Y := by
  classical
  refine Submodule.iSup_induction (fun c => geometricAt Y.tests (classFilter H.parameter.index c))
    (motive := fun d => H.heightPart b d ∈ stableGeom Y) (H.supported_parts δ) ?_ ?_ ?_
  · intro c d hd
    rw [H.heightPart_at hd b]
    split
    · have hf : FiniteOrbits (rationalTwist Y.θ) (H.fibres.Q.value ⁻¹' {c}) :=
        H.fibres.jordan.finiteOrbits (H.fibres.reps c) fun s h => by simp [h]
      apply stable_supported_le Y H.fibres.Q hf
      rw [H.parameter.supported_eq_sum (finite_singleton c), iSup_singleton]
      exact hd
    · exact Submodule.zero_mem _
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

def stablePart (b : B) : Module.End ℂ (stableGeom Y) :=
  ((H.heightPart b).comp (stableGeom Y).subtype).codRestrict (stableGeom Y)
    (fun d => H.heightPart_mem d b)

variable {S : Submodule ℂ X.tests.Q} (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)
  (q : B → S) {Ω : Set (Regular Y.φ)}

/-- The compact input at the height of the regular argument. -/
def rowAt (p : Y.tests.Index) : ℂ :=
  I (Y.tests.eval p) (q (H.height (H.parameter.index p))).val

theorem glue_slices (g : H.GermsOn S I Ω) (θ : H.orbital)
    {K : Type*} (r : K → Ω) (bound : ∃ U : Set H.fibres.T, IsCompact U ∧
      ∀ k, H.rowAt I q (r k).val + H.eval (r k).val θ ≠ 0 →
        H.parameter.index (r k).val ∈ U) :
    ∃ y : Y.tests.Q, ∀ k, Y.tests.eval (r k).val y =
      H.rowAt I q (r k).val + H.eval (r k).val θ := by
  refine glueEvaluations (fun k => H.parameter.index (r k).val)
    (fun k => Y.tests.eval (r k).val) (fun {_} h => H.parameter.project h)
    (fun h x k _ => H.parameter.eval_project h x (r k).val) _ bound ?_
  intro c
  obtain ⟨x, -, he⟩ := g (q (H.height c)) c
  have sum : ∀ᶠ p in classFilter H.parameter.index c, p ∈ Ω →
      Y.tests.eval p (x + θ.val (H.height c)) = H.rowAt I q p + H.eval p θ := by
    filter_upwards [he, H.eventually_slice θ c, (H.loc.eventually_eq c).comap H.parameter.index]
      with p hp ht hy hΩ
    change H.height (H.parameter.index p) = H.height c at hy
    rw [map_add, hp hΩ, ht]
    exact congrArg (fun b => I (Y.tests.eval p) (q b).val + H.eval p θ) hy.symm
  obtain ⟨U, hu, ho, hc⟩ := eventually_nhds_iff.mp (eventually_comap.mp sum)
  exact ⟨U, hc, ho, _, fun k hk => hu _ hk (r k).val rfl (r k).property⟩

/-- Agreement on the separating rows gives the equality on every height
part of every stable geometric distribution. -/
theorem extend_slices (sep : Separates Y Ω) (g : H.GermsOn S I Ω) (u : H.orbital)
    (hr : ∀ p : Ω, H.eval p.val u = H.rowAt I q p.val)
    (δ : stableGeom Y) (b : B) :
    δ.val (u.val b) = I (H.heightPart b δ.val) (q b).val := by
  classical
  refine Submodule.iSup_induction (fun c => geometricAt Y.tests (classFilter H.parameter.index c))
    (motive := fun d => d (u.val b) = I (H.heightPart b d) (q b).val)
    (H.supported_parts δ) ?_ ?_ ?_
  · intro c d hd
    rw [H.heightPart_at hd b]
    split
    · next h =>
      subst b
      obtain ⟨x, hx, he⟩ := g (q (H.height c)) c
      refine (H.germ_eq sep c ?_ d hd).trans (hx _ hd)
      filter_upwards [H.eventually_slice u c, he, (H.loc.eventually_eq c).comap H.parameter.index]
        with p hp hv hy hΩ
      change H.height (H.parameter.index p) = H.height c at hy
      refine hp.trans ((hr ⟨p, hΩ⟩).trans ?_)
      exact (congrArg (fun b => I (Y.tests.eval p) (q b).val) hy).trans (hv hΩ).symm
    · next h => rw [H.wrong_height u hd b h, map_zero, LinearMap.zero_apply]
  · simp
  · intro x y hx hy
    rw [LinearMap.add_apply, hx, hy, map_add, map_add, LinearMap.add_apply]

theorem extend_regular (sep : Separates Y Ω) (g : H.GermsOn S I Ω) (u : H.orbital)
    (hr : ∀ p : Ω, H.eval p.val u = H.rowAt I q p.val) (p : Y.tests.Index) :
    H.eval p u = H.rowAt I q p := by
  classical
  have h := H.extend_slices I q sep g u hr ⟨_, eval_mem_stableGeom H.fibres p⟩
    (H.height (H.parameter.index p))
  change H.eval p u = I (H.heightPart _ (Y.tests.eval p)) _ at h
  simp only [H.heightPart_at (eval_mem_geometricAt (q := H.parameter.index) p),
    ↓reduceIte] at h
  exact h

end Langlands.Stabilization.Geometric.AuxiliaryHeight
