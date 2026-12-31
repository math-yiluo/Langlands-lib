import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Langlands.Representation.CuspidalInduction.RootShift

/-! Use the unreduced cocharacter coordinates before passing to the apartment.
A compact cube suffices. It need not be a fundamental domain and some coordinates
may act trivially. In particular, no injectivity assumption is imposed on the chart. -/
noncomputable section
namespace CuspidalInduction
variable {κ : Type*} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {I : Type w} {R : Type z}

abbrev Cube (I : Type w) := I → Set.Icc (0 : ℝ) 1

def coord (c : Cube I) (i : I) : ℝ := (c i).val

theorem cube_meets (apt : (I → ℝ) → X)
    (onto : ∀ x : X, ∃ (g : G) (v : I → ℝ), g • x = apt v)
    (period : ∀ n : I → ℤ, ∃ g : G, ∀ v : I → ℝ,
      g • apt v = apt (fun i => v i - (n i : ℝ))) (x : X) :
    ∃ (g : G) (c : Cube I), g • x = apt (coord c) := by
  obtain ⟨g,v,hv⟩ := onto x
  obtain ⟨h,hh⟩ := period (fun i => ⌊v i⌋)
  let c : Cube I := fun i => ⟨Int.fract (v i), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  exact ⟨h*g,c,by rw [mul_smul,hv,hh]; rfl⟩

theorem coord_continuous : Continuous (coord (I := I)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem root_displacement (a : (I → ℝ) →L[ℝ] ℝ) (x : Cube I) :
    Tendsto (fun y : Cube I => a (coord y - coord x)) (𝓝 x) (𝓝 0) := by
  have h : Continuous (fun y : Cube I => a (coord y - coord x)) :=
    a.continuous.comp (coord_continuous.sub continuous_const)
  simpa only [sub_self,map_zero] using h.tendsto x

/-- The lower-semicontinuity argument for attainment in the full translation
coordinates. A basis of cocharacters supplies the integer translations. -/
theorem cube_depth [Finite R] [TopologicalSpace G]
    {V : Type*} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {π : Representation κ G V} (smooth : IsSmooth π)
    (K : X → ℝ≥0 → Subgroup G) (apt : (I → ℝ) → X)
    (onto : ∀ x : X, ∃ (g : G) (v : I → ℝ), g • x = apt v)
    (period : ∀ n : I → ℤ, ∃ g : G, ∀ v : I → ℝ,
      g • apt v = apt (fun i => v i - (n i : ℝ)))
    (equiv : ∀ (g : G) (x : X) (s : ℝ≥0),
      K (g • x) s = (K x s).map (MulAut.conj g).toMonoidHom)
    (basis : (𝓝 (1 : G)).HasBasis (fun _ : ℝ≥0 => True) (fun s => (K (apt 0) s : Set G)))
    (J : (I → ℝ) → ℝ≥0 → Subgroup G) (Z : ℝ≥0 → Subgroup G)
    (U : (I → ℝ) → R → ℝ → Subgroup G) (a : R → (I → ℝ) →L[ℝ] ℝ)
    (weak : ∀ x s, J x s = Z s ⊔ ⨆ i, U x i s)
    (central : Antitone Z) (root : ∀ x i, Antitone (U x i))
    (shift : ∀ x y i r, U y i r = U x i (r - a i (y-x)))
    (plateau : ∀ x r, ∃ t > r, J x t = K (apt x) r)
    (strict : ∀ x r s, r < s → J x s ≤ K (apt x) r) :
    IsLeast (depths π K) (depth π K) :=
  root_shift_depth K (apt ∘ coord) (cube_meets apt onto period) equiv
    (J ∘ coord) Z (U ∘ coord) (fun x y i => a i (coord y - coord x))
    (fun c => weak (coord c)) central (fun c => root (coord c))
    (fun c d => shift (coord c) (coord d)) (fun x i => root_displacement (a i) x)
    (fun c => plateau (coord c)) (fun c => strict (coord c))
    (nonempty_depths smooth (apt 0) basis)

end CuspidalInduction
