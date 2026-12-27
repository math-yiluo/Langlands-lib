import Langlands.Stabilization.Geometric.LeviFullRows
import Langlands.Stabilization.Geometric.LeviGermTensor

/-! Evaluating products of local geometric distributions on measured orbital quotients. -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Ordinary.TestRestrictions Langlands.Global
open scoped Classical

universe u v w t r k e z

namespace Langlands.Stabilization.Geometric.GermTensor

/-- Pull a functional on regular germs back to the orbital quotient. -/
def onQuotient (P : Tests.{u,w}) (L : Filter P.Index) (φ : Germ L ℂ →ₗ[ℂ] ℂ) :
    geometricAt P L := by
  refine ⟨φ.comp ((toGerm L).comp (regularValues P)), (Submodule.mem_dualAnnihilator _).mpr ?_⟩
  intro x hx
  have h : (regularValues P x : Germ L ℂ) = ((0 : P.Index → ℂ) : Germ L ℂ) :=
    Germ.coe_eq.mpr hx
  exact (congrArg φ h).trans (map_zero φ)

variable {V : Type u} [Fintype V] (O : V → Tests.{v,w}) (L : ∀ i, Filter (O i).Index)
    {Γ : V → Type t} (N : ∀ i, (O i).Q →ₗ[ℂ] (Γ i → ℂ)) (γ : ∀ i, Γ i)
    (h : ∀ i, (LinearMap.proj (γ i)).comp (N i) ∈ geometricAt (O i) (L i))

/-- A functional on the product germ extending the tensor of specified local coordinates. -/
def measured : Germ (Filter.pi L) ℂ →ₗ[ℂ] ℂ :=
  (geometric O L (fun _ => LinearMap.id) (fun i => ⟨_, h i⟩)).choose

theorem measured_product (x : ∀ i, (O i).Q) :
    measured O L N γ h (toGerm (Filter.pi L) (fun j => ∏ i, (O i).eval (j i) (x i))) =
      ∏ i, N i (x i) (γ i) :=
  (geometric O L (fun _ => LinearMap.id) (fun i => ⟨_, h i⟩)).choose_spec x

variable (s : Finset V)

theorem measured_span {f : (∀ i, (O i).Index) → ℂ}
    (hf : f ∈ singlePlaceSpan s (fun i => LinearMap.range (regularValues (O i)))
      (fun i => LinearMap.range (regularValues (O i)))) :
    measured O L N γ h (toGerm (Filter.pi L) f) = distributionProduct O N f γ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, a, b, rfl⟩ := hf
    obtain ⟨x, hx⟩ := a.property
    choose y hy using fun i => (b i).property
    have he : (fun j : ∀ i, (O i).Index =>
        a.val (j v) * ∏ i ∈ Finset.univ.erase v.val, (b i).val (j i)) =
        (fun j => ∏ i, (O i).eval (j i) (Function.update y v.val x i)) := by
      funext j
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val), Function.update_self, ← hx]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1, ← hy]
        rfl
    rw [he, measured_product, distributionProduct_apply]
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | add _ _ _ _ hx hy => rw [map_add, map_add, map_add, Pi.add_apply, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, map_smul, Pi.smul_apply, hx]

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type e} [∀ i, Nonempty (U i)]
    {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (J : ∀ i, Submodule ℂ (H i))
    (a : ∀ v : s, J v →ₗ[ℂ] (O v).Q) (b : ∀ i, H i →ₗ[ℂ] (O i).Q)

theorem measured_epsilon (x : globalZero p Set.univ J) :
    measured O L N γ h (toGerm (Filter.pi L)
      (R.epsilon s J (fun v => (regularValues (O v)).comp (a v))
        (fun i => (regularValues (O i)).comp (b i)) x)) =
      R.epsilon s J (fun v => (N v).comp (a v)) (fun i => (N i).comp (b i)) x γ := by
  refine (measured_span O L N γ h s ?_).trans (congrFun (R.epsilon_distributions O N s J a b x) γ)
  apply R.epsilon_mem
  · exact fun v y => ⟨a v y, rfl⟩
  · exact fun i y => ⟨b i y, rfl⟩

theorem measured_unstable {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (c : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (O v).Q)
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T)) :
    measured O L N γ h (toGerm (Filter.pi L)
      (R.unstableEpsilon s J (fun i => (regularValues (O i)).comp (b i)) σ q
        (fun v => (regularValues (O v)).comp (c v)) x)) =
      R.unstableEpsilon s J (fun i => (N i).comp (b i)) σ q
        (fun v => (N v).comp (c v)) x γ := by
  refine (measured_span O L N γ h s ?_).trans
    (congrFun (R.unstableEpsilon_distributions O N s J b σ q hq c hk x) γ)
  apply R.unstableEpsilon_mem _ _ _ _ _ hq
  · intro i y hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp (hk i hy), map_zero]
  · exact fun v y => ⟨c v y, rfl⟩
  · exact fun i y => ⟨b i y, rfl⟩

end Langlands.Stabilization.Geometric.GermTensor

open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Geometric

open GeometricTests GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}

theorem LeviEpsilon.measured_regular (O : V → Tests.{v,w}) (L : ∀ i, Filter (O i).Index)
    {Γ : V → Type t} (N : ∀ i, (O i).Q →ₗ[ℂ] (Γ i → ℂ)) (j : ∀ i, Γ i)
    (h : ∀ i, (LinearMap.proj (j i)).comp (N i) ∈ geometricAt (O i) (L i))
    (r : ∀ i : V, (O i).Test →ₗ[ℂ] ((M.localGroup i.val).toMultipleGroup.points → ℂ))
    (hr : ∀ i, Function.Injective (r i)) (s : Finset V)
    (A : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ))
    (B : ∀ i : V, Submodule ℂ ((M.localGroup i.val).toMultipleGroup.points → ℂ))
    (f : LeviEpsilon.functions O r s A B) :
    measured O L N j h (toGerm (Filter.pi L) (LeviEpsilon.regular O r hr s A B f)) =
      distributionProduct O N (LeviEpsilon.regular O r hr s A B f) j := by
  induction f using LeviEpsilon.functions_induction O r s A B with
  | prod f v g _ _ hf =>
    rw [LeviEpsilon.regular_product O r hr s A B f g hf]
    exact (measured_product O L N j h (fun i => (O i).classOf (g i))).trans
      (congrFun (distributionProduct_apply O N (fun i => (O i).classOf (g i))) j).symm
  | zero => rw [map_zero, map_zero, map_zero, map_zero]; rfl
  | add _ _ hf hg => rw [map_add, map_add, map_add, map_add, Pi.add_apply, hf, hg]
  | smul _ _ hf => rw [map_smul, map_smul, map_smul, map_smul, Pi.smul_apply, hf]

namespace LeviMeasuredPlaces

variable {ζ : W.Character} {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W)
    (frame : HaarFrame.{u}) {Γ : V → Type t}

section Ordinary
variable (L : ∀ i, Filter (D.places.tests i).Index)
    (N : ∀ i, (D.places.tests i).Q →ₗ[ℂ] (Γ i → ℂ)) (j : ∀ i, Γ i)
    (h : ∀ i, (LinearMap.proj (j i)).comp (N i) ∈ geometricAt (D.places.tests i) (L i))

def fullGerm : geometricAt (D.fullTests frame) (Filter.pi L) :=
  onQuotient _ _ (measured D.places.tests L N j h)

theorem fullGerm_apply (f : D.places.functions l s) :
    (D.fullGerm frame L N j h).val (D.fullClass l s hp hV c frame f) =
      distributionProduct D.places.tests N (D.places.regular l s f) j := by
  change measured D.places.tests L N j h (toGerm (Filter.pi L)
    (regularValues (D.fullTests frame) (D.fullClass l s hp hV c frame f))) = _
  rw [D.fullClass_values]
  exact LeviEpsilon.measured_regular D.places.tests L N j h D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary f

end Ordinary

section Rows
variable {I : V → Type r} (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)
    (L : ∀ i, Filter (I i)) (N : ∀ i, (D.localRows d i).Q →ₗ[ℂ] (Γ i → ℂ)) (j : ∀ i, Γ i)
    (h : ∀ i, (LinearMap.proj (j i)).comp (N i) ∈ geometricAt (D.localRows d i) (L i))

def rowGerm : geometricAt (D.fullRows d frame) (Filter.pi L) :=
  onQuotient _ _ (measured (D.localRows d) L N j h)

theorem rowGerm_apply (f : D.places.functions l s) :
    (D.rowGerm frame d L N j h).val (D.rowClass d l s hp hV c frame f) =
      distributionProduct (D.localRows d) N (D.rowValues d l s f) j := by
  change measured (D.localRows d) L N j h (toGerm (Filter.pi L)
    (regularValues (D.fullRows d frame) (D.rowClass d l s hp hV c frame f))) = _
  rw [D.rowClass_values]
  exact LeviEpsilon.measured_regular (D.localRows d) L N j h D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary f

end Rows
end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
