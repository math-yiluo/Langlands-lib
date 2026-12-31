import Langlands.Stabilization.Geometric.LeviMeasuredGerms

/-! # Detecting a product germ by local geometric distributions -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Global
open scoped Classical CategoryTheory.MonObj

universe u v w
namespace Langlands.Stabilization.Geometric.GermTensor

/-- Evaluate a local class against all distributions supported on the given germ. -/
def geometricValues (A : Tests.{v,w}) (L : Filter A.Index) :
    A.Q →ₗ[ℂ] (↥(geometricAt A L) → ℂ) := LinearMap.pi fun d => d.val

variable {V : Type u} [Fintype V] (O : V → Tests.{v,w}) (L : ∀ i, Filter (O i).Index)

/-- Finite linear combinations of products of the local regular values. -/
def regularSpanPi : Submodule ℂ ((∀ i, (O i).Index) → ℂ) :=
  Submodule.span ℂ (Set.range fun x : ∀ i, (O i).Q => fun j => ∏ i, (O i).eval (j i) (x i))

/-- The local geometric distributions determine the joint germ on the product span.
The testing tuple for a point is obtained by evaluating a linear choice of local
germ representatives at each coordinate. -/
theorem reconstruct :
    ∃ e : (∀ i, (O i).Index) → ∀ i, ↥(geometricAt (O i) (L i)),
      ∀ f ∈ regularSpanPi O, (distributionProduct O (fun i => geometricValues (O i) (L i)) f ∘ e)
        =ᶠ[Filter.pi L] f := by
  have hs (i : V) : Function.Surjective (toGerm (L i)) := by
    intro a
    exact Germ.inductionOn a fun g => ⟨g,rfl⟩
  choose sectionMap hsection using fun i =>
    (toGerm (L i)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hs i))
  let e := fun (j : ∀ i, (O i).Index) i =>
    onQuotient (O i) (L i) ((LinearMap.proj (j i)).comp (sectionMap i))
  refine ⟨e,fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    rw [distributionProduct_apply]
    have he (i : V) : sectionMap i (toGerm (L i) (regularValues (O i) (x i)))
        =ᶠ[L i] regularValues (O i) (x i) :=
      Germ.coe_eq.mp (LinearMap.congr_fun (hsection i) (toGerm (L i) (regularValues (O i) (x i))))
    exact (Filter.eventually_pi he).mono fun j hj => Finset.prod_congr rfl fun i _ => hj i
  | zero => rw [map_zero]; exact EventuallyEq.rfl
  | add _ _ _ _ hf hg =>
    rw [map_add]
    exact hf.add hg
  | smul a _ _ hf =>
    rw [map_smul]
    exact hf.const_smul a

theorem detect {f : (∀ i, (O i).Index) → ℂ} (hf : f ∈ regularSpanPi O) :
    distributionProduct O (fun i => geometricValues (O i) (L i)) f = 0 ↔
      toGerm (Filter.pi L) f = 0 := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := reconstruct O L
    have hz := he f hf
    rw [h] at hz
    exact Germ.coe_eq.mpr hz.symm
  · intro h
    funext j
    let N := fun i => geometricValues (O i) (L i)
    have hj : ∀ i, (LinearMap.proj (j i)).comp (N i) ∈ geometricAt (O i) (L i) :=
      fun i => (j i).property
    suffices he : distributionProduct O N f j = measured O L N j hj (toGerm (Filter.pi L) f) by
      rw [h,map_zero] at he
      exact he
    clear h
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨x,rfl⟩ := hf; rw [distributionProduct_apply,measured_product]
    | zero => rw [map_zero,map_zero,map_zero]; rfl
    | add _ _ _ _ ha hb => rw [map_add,map_add,map_add,Pi.add_apply,ha,hb]
    | smul _ _ _ ha => rw [map_smul,map_smul,map_smul,Pi.smul_apply,ha]

open GeometricTests

/-- Full Levi functions give elements of the regular product span, also when
the local tests come from stable rows. -/
theorem regular_mem {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {S : Finset (Place F)} (A : S → Tests.{v,w})
    (r : ∀ i : S, (A i).Test →ₗ[ℂ] ((M.localGroup i.val).toMultipleGroup.points → ℂ))
    (hr : ∀ i, Function.Injective (r i)) (s : Finset S)
    (B : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ))
    (C : ∀ i : S, Submodule ℂ ((M.localGroup i.val).toMultipleGroup.points → ℂ))
    (f : LeviEpsilon.functions A r s B C) :
    LeviEpsilon.regular A r hr s B C f ∈ regularSpanPi A := by
  induction f using LeviEpsilon.functions_induction A r s B C with
  | prod f v g _ _ hf =>
    rw [LeviEpsilon.regular_product A r hr s B C f g hf]
    exact Submodule.subset_span ⟨fun i => (A i).classOf (g i),rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul a _ hf => rw [map_smul]; exact Submodule.smul_mem _ a hf

end Langlands.Stabilization.Geometric.GermTensor
