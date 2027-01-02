import Langlands.Stabilization.Geometric.LeviTraceProducts
import Langlands.Stabilization.Geometric.StableLeviSum

/-! # Two-place representatives of stable Levi classes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} (K : ArchCompact W V) (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)
    (C : ∀ i, Submodule ℂ (P.fibreTests K frame hζ i).Q)

local instance cuspLeviDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _
local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ
local notation "R" => P.fibreRows K frame hζ

/-- Each local cusp test is imposed on its measured stable orbital class. -/
abbrev cuspProducts (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :=
  (D).places.traceProducts l s hV hp c (fun i => (C i).comap ((O) i).classOf)

/-- Levi classes admitting a two-place representative after height restriction. -/
def cuspidalLevi (hw : P.OnLifts N) : Submodule ℂ (P.LeviQ K frame hζ l s) :=
  ((TraceProducts.cuspidal (P.cuspProducts K frame hζ l s hp c C hV)).map B.stablyNull.mkQ).comap
    (restrictLevi frame hζ l s hp c N hw)

variable (v : s) (a : (P.fibreTests K frame hζ v).Q)
    (b : ∀ i, (P.fibreTests K frame hζ i).Q)
    (ha : (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v a)
    (hb : ∀ i, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i))

include ha hb in
theorem singleClass_factors :
    ∃ g : ∀ i, (D).places.factor l s v i,
      (∀ i, ((O) i).classOf (g i).val = Function.update b v.val a i) ∧
      (LinearMap.ker (P.leviValues frame hζ l s K)).mkQ ((D).places.assemble l s v g) =
        P.singleClass K frame hζ l s v a b ha hb := by
  have h (i : V) : ∃ x : (D).places.factor l s v i,
      ((O) i).classOf x.val = Function.update b v.val a i := by
    by_cases hi : i = v.val
    · subst i
      obtain ⟨f,hf,ef⟩ := (D).rowProjected_lift l s (R) v ha
      rw [Function.update_self]
      exact ⟨⟨_,((D).places.mem_factor_self l s v _).mpr hf⟩,ef⟩
    obtain ⟨f,hf,ef⟩ := (D).rowCompact_lift (R) i (hb i)
    rw [Function.update_of_ne hi]
    exact ⟨⟨_,((D).places.mem_factor_ne l s v hi _).mpr hf⟩,ef⟩
  choose g hg using h
  refine ⟨g,hg,?_⟩
  apply leviRead_injective frame hζ l s
  rw [leviRead_singleClass]
  refine (LeviEpsilon.regular_product (O) (D).places.embed (D).places.faithful s
    ((D).places.special l s) (D).places.ordinary ((D).places.assemble l s v g)
    (fun i => (g i).val) ((D).places.assemble_apply l s v g)).trans ?_
  funext r
  change (∏ i, regularValues ((O) i) (((O) i).classOf (g i).val) (r i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val),hg,Function.update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
  rw [hg, Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem singleClass_mem (hc : AtTwo C (Function.update b v.val a)) :
    P.singleClass K frame hζ l s v a b ha hb ∈ P.cuspidalLevi K frame hζ l s hp c N C hw := by
  obtain ⟨g,hg,eg⟩ := P.singleClass_factors K frame hζ l s v a b ha hb
  rw [← eg]
  have h : AtTwo (fun i => (C i).comap ((O) i).classOf) (fun i => (g i).val) := by
    change AtTwo C (fun i => ((O) i).classOf (g i).val)
    rw [funext hg]
    exact hc
  exact ⟨_,(D).places.traceProducts_mem l s hp hV c _ v g h,rfl⟩

end Langlands.Stabilization.Geometric.HaarFamily
