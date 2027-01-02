import Langlands.Stabilization.Geometric.AuxiliaryProductSupport
import Langlands.Stabilization.Geometric.LocalHeckeEmbedding
import Langlands.Stabilization.Geometric.LeviEpsilonOrbits

/-! # Tests for single-place products on an auxiliary group -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarishChandraSchwartz Topology
open scoped Classical CategoryTheory.MonObj Pointwise

universe u w
namespace Langlands.Stabilization.Geometric
open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology
  GlobalKGroup.factorPoints_isTopologicalGroup GlobalKGroup.factorPoints_t2Space
  GlobalKGroup.factorPoints_locallyCompactSpace GlobalKGroup.factorPoints_totallyDisconnectedSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}

/-- One bound for each global component having a given local component. -/
def projectedAt (W : GlobalCentralTorus M) (v : V) :
    Submodule ℂ ((M.localGroup v.val).toMultipleGroup.points → ℂ) :=
  ⨅ i, (projectedFactor W i v.val).comap (localPart M i v)

theorem mem_projectedAt {v : V} {g : (M.localGroup v.val).toMultipleGroup.points → ℂ} :
    g ∈ projectedAt W v ↔ ∀ i, localPart M i v g ∈ projectedFactor W i v.val :=
  Submodule.mem_iInf _

namespace LeviPlaceTests

variable (D : LeviPlaceTests.{u,w} ζ K) (s : Finset V)

/-- The full product before restriction to the height domain. -/
abbrev auxiliaryFunctions :=
  LeviEpsilon.functions D.tests D.embed s (fun v => projectedAt W v.val) D.ordinary

theorem auxiliary_support (i : M.Index) (f : D.auxiliaryFunctions s) :
    (fun x => f.val ⟨M.indices V i, x⟩) ∈ projectedSupport W V i := by
  obtain ⟨g, y, hy, rfl⟩ := f
  let B := fun v : V => (D.ordinary v).map (localPart M i v)
  have hb : ∀ v, ∀ b ∈ B v, HasCompactSupportModulo (W.factorImage i v.val) b := by
    rintro v _ ⟨a, ha, rfl⟩
    rw [D.ordinary_eq] at ha
    exact (localHecke_ordinary i ha).1
  apply singlePlaceSpan_le_projectedSupport (s := s)
    (E := fun v => projectedFactor W i v.val.val) (fun v => le_rfl) hb
  let r : ((∀ w : V, (M.localGroup w.val).toMultipleGroup.points) → ℂ) →ₗ[ℂ]
      ((∀ w : V, M.factorPoints i w.val) → ℂ) :=
    (LinearMap.pi fun x => LinearMap.proj ⟨M.indices V i, x⟩).comp (onComponents M V)
  suffices h : singlePlaceSpan s (fun v => projectedAt W v.val ⊓ LinearMap.range (D.embed v))
      (fun v => D.ordinary v ⊓ LinearMap.range (D.embed v)) ≤
      (singlePlaceSpan s (fun v => projectedFactor W i v.val.val) B).comap r from h hy
  apply Submodule.span_le.mpr
  rintro _ ⟨v, a, b, rfl⟩
  apply Submodule.mem_comap.mpr
  exact Submodule.subset_span ⟨v, ⟨_, mem_projectedAt.mp a.property.1 i⟩,
    fun j => ⟨localPart M i j (b j).val, ⟨_, (b j).property.1, rfl⟩⟩, rfl⟩

private theorem embed_factor (v : V) (f : (D.tests v).Test) :
    HeckeFactor ζ K v (D.embed v f) := by
  rcases v with ⟨v|v,h⟩
  · exact f.property.1
  exact LocalLeviTests.hecke D.unitary v (D.chart v h) (D.frame ⟨.inr v, h⟩) K h f

private theorem embed_level (i : M.Index) (v : FinitePlace F) (hv : Sum.inr v ∈ V)
    (f : (D.tests ⟨.inr v,hv⟩).Test) :
    ∃ L : CompactOpenSubgroup (M.factorPoints i (.inr v)),
      IsBiInvariant L.toSubgroup (localPart M i ⟨.inr v,hv⟩ (D.embed ⟨.inr v,hv⟩ f)) :=
  (f ((M.localization (.inr v)).index i)).val.property.1

private theorem auxiliary_regular (i : M.Index) (f : D.auxiliaryFunctions s) :
    (fun x => f.val ⟨M.indices V i, x⟩) ∈ componentCentral ζ V (M.indices V i) ⊓
      (K.regular (M.indices V i) ⊓ M.finiteSmooth i V) := by
  induction f using LeviEpsilon.functions_induction D.tests D.embed s
      (fun v => projectedAt W v.val) D.ordinary with
  | prod f v g _ _ hf =>
    let a : ∀ w : V, M.factorPoints i w.val → ℂ := fun w => localPart M i w (D.embed w (g w))
    rw [show (fun x => f.val ⟨M.indices V i, x⟩) = (fun x => ∏ w, a w (x w)) from
      funext fun x => hf ⟨M.indices V i,x⟩]
    refine ⟨?_, K.regular_prod (M.indices V i) a (fun w => (D.embed_factor w (g w)).regular _),
      M.product_finiteSmooth i V a (fun w hw => D.embed_level i w hw (g ⟨.inr w, hw⟩))⟩
    intro x z
    change (∏ w : V, a w (rationalPoints.map
      ((W.localTorus w.val).embed (M.indices V i w)) (z w) * x w)) =
      ((∏ w : V, ζ.localCharacter w.val (z w) : ℂˣ) : ℂ)⁻¹ * ∏ w : V, a w (x w)
    rw [Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (D.embed_factor w (g w)).central _ _ _
  | zero => exact Submodule.zero_mem _
  | add _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c _ hf => exact Submodule.smul_mem _ c hf

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

include hV in
theorem auxiliary_almostCompact (f : D.auxiliaryFunctions s) : f.val ∈ almostCompact ζ K := by
  apply mem_almostCompact.mpr
  intro i
  obtain ⟨hc, hr, hl⟩ := D.auxiliary_regular s i f
  exact ⟨hc, hr, hl, heightKernelSupport_of_projectedSupport hV (D.auxiliary_support s i f)⟩

/-- Restrict these same functions to the domain of the geometric trace formula. -/
def auxiliary_restrict (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    D.auxiliaryFunctions s →ₗ[ℂ] (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space where
  toFun f := ⟨f.val ∘ forgetHeight W V, restrict_of_projectedSupport hV _
    (D.auxiliary_almostCompact s hV f) (fun i => D.auxiliary_support s i f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hV in
theorem auxiliary_bounds (f : D.auxiliaryFunctions s) :
    f.val ∈ almostCompact ζ K ∧
    f.val ∘ forgetHeight W V ∈ (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space ∧
    ∀ (i : M.Index) (a : RealCharacterDual F (M.component i).G),
      ∃ C : Set (M.ComponentPoints V (M.indices V i)), IsCompact C ∧
        C ⊆ {x | (M.height V i x).toAdd = a} ∧
        tsupport (fun x => f.val ⟨M.indices V i, x⟩) ∩ {x | (M.height V i x).toAdd = a} ⊆
          (W.heightKernel i V : Set (M.ComponentPoints V (M.indices V i))) * C :=
  ⟨D.auxiliary_almostCompact s hV f, (D.auxiliary_restrict s hV f).property,
    fun i => compact_fibre_of_projectedSupport hV (D.auxiliary_support s i f)⟩

end LeviPlaceTests
end Langlands.Stabilization.Geometric
