import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Continuous annihilators for closed systems of formal coefficients -/

noncomputable section
open Module Filter Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.JetDual

/-- Every algebraic linear functional on the continuous dual is evaluation. -/
def Realized (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] : Prop :=
  ∀ Φ : Dual ℂ (E →L[ℂ] ℂ), ∃ x : E, ∀ f : E →L[ℂ] ℂ, f x = Φ f

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Interpolation on finitely many continuous forms is purely algebraic. -/
theorem interpolate (Φ : Dual ℂ (E →L[ℂ] ℂ)) {ι : Type*} [Fintype ι]
    (f : ι → E →L[ℂ] ℂ) : ∃ x : E, ∀ i, f i x = Φ (f i) := by
  classical
  let L : E →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i => (f i).toLinearMap
  let y : ι → ℂ := fun i => Φ (f i)
  suffices y ∈ LinearMap.range L by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, congrFun hx⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
  intro g hg
  let a : ι → ℂ := fun i => g (Pi.single i 1)
  have expand (z : ι → ℂ) : g z = ∑ i, a i * z i := by
    conv => lhs; rw [pi_eq_sum_univ' z]
    simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  have hz : ∑ i, a i • f i = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have he := (Submodule.mem_dualAnnihilator _).mp hg (L x) ⟨x, rfl⟩
    rw [expand] at he
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
    exact he
  rw [expand]
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero, y] using congrArg Φ hz

/-- Closedness of the space of coefficient systems forces the interpolation net to
converge. This also works for an uncountable set of coefficients. -/
theorem realized_of_closedEmbedding {ι : Type*} (J : E →L[ℂ] (ι → ℂ))
    (hJ : IsClosedEmbedding J) : Realized E := by
  classical
  intro Φ
  have hint (s : Finset (E →L[ℂ] ℂ)) : ∃ x : E, ∀ f ∈ s, f x = Φ f := by
    obtain ⟨x, hx⟩ := interpolate Φ (fun i : s => i.val)
    exact ⟨x, fun f hf => hx ⟨f, hf⟩⟩
  choose x hx using hint
  have hlim (f : E →L[ℂ] ℂ) : Tendsto (f ∘ x) atTop (𝓝 (Φ f)) :=
    tendsto_const_nhds.congr' ((eventually_finset_mem_atTop f).mono fun s hs => (hx s f hs).symm)
  let c (i : ι) : E →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp J
  have ht : Tendsto (J ∘ x) atTop (𝓝 (fun i => Φ (c i))) :=
    tendsto_pi_nhds.mpr fun i => hlim (c i)
  obtain ⟨z, hz⟩ := hJ.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun s => ⟨x s, rfl⟩)
  have hxz : Tendsto x atTop (𝓝 z) := hJ.tendsto_nhds_iff.mpr (hz.symm ▸ ht)
  exact ⟨z, fun f => tendsto_nhds_unique ((f.continuous.tendsto z).comp hxz) (hlim f)⟩

/-- In the other direction the coordinate functionals separate points. -/
theorem separating_of_injective {ι : Type*} (J : E →L[ℂ] (ι → ℂ))
    (hJ : Function.Injective J) : SeparatingDual ℂ E where
  exists_ne_zero' x hx := by
    by_contra! h
    apply hx
    apply hJ
    rw [map_zero]
    exact funext fun i => h ((ContinuousLinearMap.proj i).comp J)

/-- Continuous annihilator, without a closure operation on the dual. -/
def ann (S : Submodule ℂ E) : Submodule ℂ (E →L[ℂ] ℂ) where
  carrier := {f | ∀ x ∈ S, f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg x hx => by rw [add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' := fun a _ hf x hx => by rw [smul_apply, hf x hx, smul_zero]

def vanishing (D : Submodule ℂ (E →L[ℂ] ℂ)) : Submodule ℂ E where
  carrier := {x | ∀ f ∈ D, f x = 0}
  zero_mem' := fun f _ => map_zero f
  add_mem' := fun {x y} hx hy f hf => by rw [map_add, hx f hf, hy f hf, add_zero]
  smul_mem' := fun a _ hx f hf => by rw [map_smul, hx f hf, smul_zero]

theorem ann_vanishing (hE : Realized E) (D : Submodule ℂ (E →L[ℂ] ℂ)) :
    ann (vanishing D) = D := by
  refine le_antisymm ?_ (fun f hf x hx => hx f hf)
  intro f hf
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
  intro Φ hΦ
  obtain ⟨x, hx⟩ := hE Φ
  rw [← hx]
  exact hf x fun g hg => (hx g).trans ((Submodule.mem_dualAnnihilator _).mp hΦ g hg)

def pull (L : E →L[ℂ] F) : (F →L[ℂ] ℂ) →ₗ[ℂ] (E →L[ℂ] ℂ) where
  toFun f := f.comp L
  map_add' _ _ := by apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply ContinuousLinearMap.ext; intro; rfl

theorem vanishing_pull [SeparatingDual ℂ F] (L : E →L[ℂ] F) :
    vanishing (LinearMap.range (pull L)) = LinearMap.ker L.toLinearMap := by
  ext x
  constructor
  · intro hx
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro f
    rw [map_zero]
    exact hx _ ⟨f, rfl⟩
  · intro hx f hf
    obtain ⟨g, rfl⟩ := hf
    change g (L x) = 0
    rw [show L x = 0 from hx, map_zero]

theorem range_pull [SeparatingDual ℂ F] (hE : Realized E) (L : E →L[ℂ] F) :
    LinearMap.range (pull L) = ann (LinearMap.ker L.toLinearMap) := by
  rw [← vanishing_pull, ann_vanishing hE]

theorem pull_surjective [SeparatingDual ℂ F] (hE : Realized E) (L : E →L[ℂ] F)
    (hinj : Function.Injective L) : Function.Surjective (pull L) := by
  rw [← LinearMap.range_eq_top, range_pull hE, LinearMap.ker_eq_bot.mpr hinj]
  exact top_unique fun f _ x hx => by rw [show x = 0 from hx, map_zero]

/-- The annihilator of simultaneous equations is an algebraic sum of pullbacks. -/
theorem ann_equations (hE : Realized E) {ι : Type*} {B : ι → Type*}
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, SeparatingDual ℂ (B i)] (L : ∀ i, E →L[ℂ] B i) :
    ann (⨅ i, LinearMap.ker (L i).toLinearMap) = ⨆ i, LinearMap.range (pull (L i)) := by
  rw [← ann_vanishing hE (⨆ i, LinearMap.range (pull (L i)))]
  congr 1
  ext x
  rw [Submodule.mem_iInf]
  constructor
  · intro hx
    let U : Submodule ℂ (E →L[ℂ] ℂ) := ann (Submodule.span ℂ {x})
    have hu : (⨆ i, LinearMap.range (pull (L i))) ≤ U := by
      refine iSup_le fun i f hf => ?_
      obtain ⟨g, rfl⟩ := hf
      intro y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change g (L i (a • x)) = 0
      rw [map_smul, show L i x = 0 from hx i, smul_zero, map_zero]
    exact fun f hf => hu hf x (Submodule.subset_span (Set.mem_singleton x))
  · intro hx i
    rw [← vanishing_pull]
    exact fun f hf => hx f (le_iSup (fun j => LinearMap.range (pull (L j))) i hf)

end Langlands.Endoscopy.GeometricTransfer.JetDual
