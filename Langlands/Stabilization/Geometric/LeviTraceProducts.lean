import Langlands.Stabilization.Geometric.LeviPlaceTests
import Langlands.Stabilization.Geometric.LeviEpsilonOrbits
import Langlands.Stabilization.Geometric.FullTestProducts

/-! # The Levi factors as product tests for the geometric trace -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.LeviPlaceTests
open GeometricTests

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} (D : LeviPlaceTests.{u,w} ζ K)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W)

local instance traceProductsDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _

/-- Impose projected support at the exceptional place and ordinary support elsewhere. -/
def factor (v : s) (i : V) : Submodule ℂ (D.tests i).Test :=
  (Function.update D.ordinary v.val (D.special l s v) i).comap (D.embed i)

theorem mem_factor_self (v : s) (f : (D.tests v).Test) :
    f ∈ D.factor l s v v ↔ D.embed v f ∈ D.special l s v := by
  rw [factor,Function.update_self,Submodule.mem_comap]

theorem mem_factor_ne (v : s) {i : V} (hi : i ≠ v.val) (f : (D.tests i).Test) :
    f ∈ D.factor l s v i ↔ D.embed i f ∈ D.ordinary i := by
  rw [factor,Function.update_of_ne hi,Submodule.mem_comap]

/-- The unrestricted product as a member of the single-place function span. -/
def assemble (v : s) (g : ∀ i, D.factor l s v i) : D.functions l s := by
  let y := orbitalProduct D.embed (fun i => (g i).val)
  let b : ∀ i, ↥(D.ordinary i ⊓ LinearMap.range (D.embed i)) := fun i =>
    if hi : i = v.val then 0 else ⟨_,(D.mem_factor_ne l s v hi _).mp (g i).property,(g i).val,rfl⟩
  refine ⟨onComponents M V y, y, Submodule.subset_span ⟨v,⟨_,
    (D.mem_factor_self l s v _).mp (g v).property,(g v).val,rfl⟩,b,?_⟩,rfl⟩
  funext x
  rw [show y x = ∏ i, D.embed i (g i).val (x i) from rfl,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val)]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
  simp only [b,dite_eq_right (Finset.mem_erase.mp hi).1]

theorem assemble_apply (v : s) (g : ∀ i, D.factor l s v i) (x : M.Points V) :
    (D.assemble l s v g).val x = ∏ i, D.embed i (g i).val ⟨x.1 i,x.2 i⟩ := rfl

/-- Every Levi function is a finite combination of the assembled products. -/
theorem assemble_span :
    Submodule.span ℂ (Set.range fun p : Σ v : ↥s, ∀ i, D.factor l s v i =>
      D.assemble l s p.1 p.2) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro f
  induction f using LeviEpsilon.functions_induction D.tests D.embed s (D.special l s) D.ordinary with
  | prod f v g hv hg hf =>
    have h (i : V) : g i ∈ D.factor l s v i := by
      by_cases hi : i = v.val
      · subst i; exact (D.mem_factor_self l s v _).mpr hv
      exact (D.mem_factor_ne l s v hi _).mpr (hg i hi)
    exact Submodule.subset_span ⟨⟨v,fun i => ⟨_,h i⟩⟩,Subtype.ext (funext fun x => (hf x).symm)⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul a _ hf => exact Submodule.smul_mem _ a hf

/-- Realize each choice of exceptional place as full test products. -/
def fullFactors (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (c : l.Center Z W) (v : s) :
    FullTestProducts (hecke ζ V hV ((centralHeight W).2.2.2 V) K) (fun i => ↥(D.factor l s v i)) where
  r i := (D.embed i).domRestrict (D.factor l s v i)
  faithful i := (D.faithful i).comp Subtype.val_injective
  mem g := (D.bounds l s hp hV c (D.assemble l s v g)).2.1

/-- The restriction of the assembled functions with specified local cusp subspaces. -/
def traceProducts (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (c : l.Center Z W) (C : ∀ i, Submodule ℂ (D.tests i).Test) (v : s) :
    TraceProducts ↥V (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space where
  H i := D.factor l s v i
  prod := (D.fullFactors l s hV hp c v).onDomain
  cusp i := (C i).comap (D.factor l s v i).subtype

theorem traceProducts_mem (C : ∀ i, Submodule ℂ (D.tests i).Test) (v : s)
    (g : ∀ i, D.factor l s v i) (hc : AtTwo C (fun i => (g i).val)) :
    (D.traceProducts l s hV hp c C v).prod g ∈ TraceProducts.cuspidal (D.traceProducts l s hV hp c C) :=
  (le_iSup (fun w => twoPlace (D.traceProducts l s hV hp c C w).prod
    (D.traceProducts l s hV hp c C w).cusp) v) (product_mem hc)

end Langlands.Stabilization.Geometric.LeviPlaceTests
