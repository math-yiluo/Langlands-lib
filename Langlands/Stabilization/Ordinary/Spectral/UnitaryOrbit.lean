import Langlands.TraceFormula.Ordinary.UnitaryClass
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Representation.Archimedean.UnitaryFiniteTupleDensity
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! Simultaneous finite tuple density for inequivalent unitary classes. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

open scoped InnerProductSpace Classical
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary Langlands.Archimedean
open Langlands.Analysis.Meromorphic (piAssemble piInclude)

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
    (M : UnitaryModel.{u,v} G)

def ambient : G →* (M.E →L[ℂ] M.E) where
  toFun g := (⟨M.ρ g, M.isometry g⟩ : M.E →ₗᵢ[ℂ] M.E).toContinuousLinearMap
  map_one' := by
    ext x
    change M.ρ 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change M.ρ (g * h) x = M.ρ g (M.ρ h x)
    rw [map_mul]
    rfl

def action : G →* (M.P.space →L[ℂ] M.P.space) :=
  IsotypicTrace.restrictAction (ambient M) M.P.space M.P.irreducible.2.2.1

theorem unitary (g : G) (x y : M.P.space) :
    ⟪action M g x, action M g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨M.ρ g, M.isometry g⟩ : M.E →ₗᵢ[ℂ] M.E).inner_map_map x.val y.val

theorem irreducible : IsTopologicallyIrreducible (action M) :=
  ⟨Submodule.nontrivial_iff_ne_bot.mpr M.P.irreducible.2.1,
    IsotypicTrace.restrictAction_irreducible (ambient M) M.P.space
      M.P.irreducible.2.2.1 M.P.irreducible.2.2.2⟩

variable {X : Type*} (r : X → UnitaryClass.{u,v} G)

abbrev Space (a : X) := ↥(r a).model.P.space

private theorem natural (hr : Function.Injective r) (T : ∀ a, Space r a →L[ℂ] Space r a)
    {a b : X} (B : Space r a →L[ℂ] Space r b)
    (hB : ∀ g x, B (action (r a).model g x) = action (r b).model g (B x))
    (x : Space r a) : B (T a x) = T b (B x) := by
  by_cases hab : a = b
  · subst b
    obtain ⟨c,hc⟩ := exists_eq_scalar_of_unitary_commute _ (unitary (r a).model)
      (irreducible _) B (fun g => ContinuousLinearMap.ext (hB g))
    rw [hc]
    simp
  · have hz : B = 0 := by
      by_contra hn
      obtain ⟨e,he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner _ _
        (unitary (r a).model) (unitary (r b).model) (irreducible _) (irreducible _) ⟨B,hB⟩ hn
      apply hab
      apply hr
      simpa only [UnitaryClass.ofModel_model] using
        (UnitaryClass.ofModel_eq_iff (r a).model (r b).model).mpr ⟨e,he⟩
    simp [hz]

variable {ι : Type*} [Fintype ι] (l : ι → X)

/-- A label may occur repeatedly, with one test vector per occurrence. -/
abbrev Tuple := PiLp 2 (fun i => Space r (l i))

def diagonal (T : ∀ a, Space r a →L[ℂ] Space r a) : Tuple r l →L[ℂ] Tuple r l :=
  piAssemble fun i => (T (l i)).comp (PiLp.proj 2 (fun j => Space r (l j)) i)

def joint : G →* (Tuple r l →L[ℂ] Tuple r l) where
  toFun g := diagonal r l (fun a => action (r a).model g)
  map_one' := by
    ext1 x
    ext1 i
    change action (r (l i)).model 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    ext1 x
    ext1 i
    change action (r (l i)).model (g * h) (x i) = _
    rw [map_mul]
    rfl

private theorem joint_unitary (g : G) (x y : Tuple r l) :
    ⟪joint r l g x, joint r l g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => unitary (r (l i)).model g (x i) (y i)

private theorem joint_include (g : G) (i : ι) (x : Space r (l i)) :
    joint r l g (piInclude (Fib := fun j => Space r (l j)) i x) =
      piInclude (Fib := fun j => Space r (l j)) i (action (r (l i)).model g x) := by
  ext1 j
  change action (r (l j)).model g (piInclude (Fib := fun k => Space r (l k)) i x j) = _
  by_cases h : j = i
  · subst j
    simp [piInclude]
  · simp [piInclude, h]

theorem joint_closure (hr : Function.Injective r) (x : Tuple r l)
    (T : ∀ a, Space r a →L[ℂ] Space r a) :
    diagonal r l T x ∈ (Submodule.span ℂ (Set.range fun g => joint r l g x)).topologicalClosure := by
  let D := Submodule.span ℂ (Set.range fun g => joint r l g x)
  let W := D.topologicalClosure
  have hw : IsClosed (W : Set (Tuple r l)) := D.isClosed_topologicalClosure
  have hd (g : G) : D ≤ D.comap (joint r l g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    change joint r l g (joint r l h x) ∈ D
    exact Submodule.subset_span ⟨g * h, by
      change joint r l (g * h) x = _
      rw [map_mul, mul_apply_eq_comp]⟩
  have hstable (g : G) : W ≤ W.comap (joint r l g).toLinearMap :=
    D.topologicalClosure_minimal (fun z hz => D.le_topologicalClosure (hd g hz))
      (hw.preimage (joint r l g).continuous)
  let : CompleteSpace W := hw.completeSpace_coe
  let P := W.starProjection
  have hp (g : G) (z : Tuple r l) : P (joint r l g z) = joint r l g (P z) :=
    starProjection_commutes_of_invariant (joint r l) W hw
      (fun g _ hz => hstable g hz) (joint_unitary r l) g z
  let incl (i : ι) := piInclude (Fib := fun j => Space r (l j)) i
  let B (i j : ι) := (PiLp.proj 2 (fun k => Space r (l k)) i).comp (P.comp (incl j))
  have hb (i j : ι) (g : G) (v : Space r (l j)) :
      B i j (action (r (l j)).model g v) = action (r (l i)).model g (B i j v) := by
    change P (piInclude (Fib := fun k => Space r (l k)) j (action (r (l j)).model g v)) i = _
    rw [← joint_include, hp]
    rfl
  have he (z : Tuple r l) (i : ι) : P z i = ∑ j, B i j (z j) := by
    have hz : z = ∑ j, incl j (z j) := by
      ext j
      simp [incl, piInclude, Finset.sum_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hx : x ∈ W := D.le_topologicalClosure (Submodule.subset_span ⟨1, by simp⟩)
  have hpx : P x = x := W.starProjection_eq_self_iff.mpr hx
  apply W.starProjection_eq_self_iff.mp
  change P (diagonal r l T x) = _
  ext1 i
  rw [he]
  change ∑ j, B i j (T (l j) (x j)) = T (l i) (x i)
  conv_rhs => rw [← hpx, he, map_sum]
  exact Finset.sum_congr rfl fun j _ => natural r hr T (B i j) (hb i j) (x j)

/-- Finite-dimensional linear observations turn approximation into exact membership. -/
theorem observe (hr : Function.Injective r) (x : Tuple r l)
    (T : ∀ a, Space r a →L[ℂ] Space r a)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    (q : Tuple r l →L[ℂ] Y) (V : Submodule ℂ Y)
    (h : ∀ g, q (joint r l g x) ∈ V) : q (diagonal r l T x) ∈ V := by
  have hs : Submodule.span ℂ (Set.range fun g => joint r l g x) ≤ V.comap q.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact h g
  exact Submodule.topologicalClosure_minimal _ hs
    (V.closed_of_finiteDimensional.preimage q.continuous) (joint_closure r l hr x T)

end Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit
