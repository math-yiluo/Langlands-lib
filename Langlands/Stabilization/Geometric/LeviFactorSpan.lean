import Langlands.Stabilization.Geometric.LeviAlmostProducts
import Langlands.Stabilization.Geometric.ProductTransform

/-! # Realizing local Levi factors on the full product and on the height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.Global.AdelicGroupPoints
open scoped Classical CategoryTheory.MonObj Pointwise

universe u

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology
  GlobalKGroup.factorPoints_isTopologicalGroup GlobalKGroup.factorPoints_t2Space
  GlobalKGroup.factorPoints_locallyCompactSpace GlobalKGroup.factorPoints_totallyDisconnectedSpace

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {m : GlobalLeviEmbedding M G}
    {s : Finset V}

/-- A function on the local multiple group restricted to a global component. -/
def localPart (M : GlobalKGroup F) (i : M.Index) (w : V) :
    ((M.localGroup w.val).toMultipleGroup.points → ℂ) →ₗ[ℂ] (M.factorPoints i w.val → ℂ) :=
  LinearMap.pi fun x => LinearMap.proj ⟨(M.localization w.val).index i, x⟩

/-- Regroup the components and their points without imposing any height condition. -/
def onComponents (M : GlobalKGroup F) (V : Finset (Place F)) :
    ((∀ w : V, (M.localGroup w.val).toMultipleGroup.points) → ℂ) →ₗ[ℂ] (M.Points V → ℂ) :=
  LinearMap.pi fun x => LinearMap.proj (fun w => ⟨x.1 w, x.2 w⟩)

theorem onComponents_injective (M : GlobalKGroup F) (V : Finset (Place F)) :
    Function.Injective (onComponents M V) := by
  intro f g h
  funext x
  exact congrFun h ⟨fun w => (x w).1, fun w => (x w).2⟩

/-- The distinguished set can be smaller than the set of all full-rank
finite places. The bounds refer only to the spaces used in the products. -/
structure LeviFactors (m : GlobalLeviEmbedding M G) (ζ : W.Character) (K : ArchCompact W V)
    (s : Finset V)
    (A : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ))
    (B : ∀ w : V, Submodule ℂ ((M.localGroup w.val).toMultipleGroup.points → ℂ)) : Prop where
  places : ∀ i, s ⊆ M.splittingCoordinates i (m.map i) V
  special : ∀ i (w : s), ∀ f ∈ A w,
    M.SupportBoundsAt i (m.map i) w.val.val (W.factorImage i w.val.val)
      (localPart M i w.val f) ∧ FactorCentral ζ i w.val (localPart M i w.val f)
  level : ∀ i (v : FinitePlace F) (hv : Sum.inr v ∈ V) (h : (⟨.inr v, hv⟩ : V) ∈ s),
    ∀ f ∈ A ⟨⟨.inr v, hv⟩, h⟩, localPart M i (⟨.inr v, hv⟩ : V) f ∈ (M.factorHeightChart i v).ac
  ordinary : ∀ i w, ∀ f ∈ B w, OrdinaryFactor ζ K i w (localPart M i w f)

namespace LeviFactors

variable {A : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ)}
  {B : ∀ w : V, Submodule ℂ ((M.localGroup w.val).toMultipleGroup.points → ℂ)}
  (P : LeviFactors m ζ K s A B) (i : M.Index)

private def exceptional (m : GlobalLeviEmbedding M G)
    (A : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ))
    (w : M.splittingCoordinates i (m.map i) V) : Submodule ℂ (M.factorPoints i w.val.val → ℂ) :=
  if h : w.val ∈ s then (A ⟨w.val, h⟩).map (localPart M i w.val) else ⊥

include P in
private theorem component_mem (f : singlePlaceSpan s A B) :
    (fun x => onComponents M V f.val ⟨M.indices V i, x⟩) ∈
      singlePlaceSpan (M.splittingCoordinates i (m.map i) V)
        (exceptional i m A) (fun w => (B w).map (localPart M i w)) := by
  let r : ((∀ w : V, (M.localGroup w.val).toMultipleGroup.points) → ℂ) →ₗ[ℂ]
      ((∀ w : V, M.factorPoints i w.val) → ℂ) :=
    (LinearMap.pi fun x => LinearMap.proj ⟨M.indices V i, x⟩).comp (onComponents M V)
  suffices h : singlePlaceSpan s A B ≤
      (singlePlaceSpan (M.splittingCoordinates i (m.map i) V)
        (exceptional i m A) (fun w => (B w).map (localPart M i w))).comap r from h f.property
  apply Submodule.span_le.mpr
  rintro _ ⟨v, a, b, rfl⟩
  let u : M.splittingCoordinates i (m.map i) V := ⟨v.val, P.places i v.property⟩
  have ha : localPart M i v.val a.val ∈ exceptional i m A u := by
    rw [exceptional, dite_eq_left (show u.val ∈ s from v.property)]
    exact ⟨_, a.property, rfl⟩
  apply Submodule.mem_comap.mpr
  exact Submodule.subset_span ⟨u, ⟨_, ha⟩,
    fun w => ⟨localPart M i w (b w).val, ⟨_, (b w).property, rfl⟩⟩, rfl⟩

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : m.Center Z W)

include hV c P in
theorem component (f : singlePlaceSpan s A B) :
    m.SupportedProducts V i W (fun x => onComponents M V f.val ⟨M.indices V i, x⟩) ∧
    (fun x => onComponents M V f.val ⟨M.indices V i, x⟩) ∈ almostCompactComponent ζ K i := by
  refine almostCompact_products hV c ?_ ?_ ?_ (P.component_mem i f)
  · intro w a ha
    unfold exceptional at ha
    split_ifs at ha with hw
    · obtain ⟨b, hb, rfl⟩ := ha
      exact P.special i ⟨w.val, hw⟩ b hb
    rw [Submodule.mem_bot] at ha
    subst a
    refine ⟨?_, fun _ _ => by simp⟩
    rcases w with ⟨⟨v | v, hv⟩, h⟩
    · have h' := (Finset.mem_filter.mp h).2
      simp at h'
    exact ⟨fun _ => ⟨∅, isCompact_empty, by simp⟩, ∅, isCompact_empty, by simp⟩
  · intro v hv h a ha
    unfold exceptional at ha
    split_ifs at ha with hw
    · obtain ⟨b, hb, rfl⟩ := ha
      exact P.level i v hv hw b hb
    rw [Submodule.mem_bot] at ha
    exact ha.symm ▸ Submodule.zero_mem _
  · rintro w _ ⟨b, hb, rfl⟩
    exact P.ordinary i w b hb

include P hV c in
theorem mem (f : singlePlaceSpan s A B) : onComponents M V f.val ∈ almostCompact ζ K :=
  mem_almostCompact.mpr fun i => (P.component i hV c f).2

/-- Full functions retain their values at every height. -/
def realize (P : LeviFactors m ζ K s A B) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (c : m.Center Z W) : singlePlaceSpan s A B →ₗ[ℂ] almostCompact ζ K where
  toFun f := ⟨onComponents M V f.val, P.mem hV c f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realize_injective : Function.Injective (P.realize hV c) :=
  fun _ _ h => Subtype.ext (onComponents_injective M V (congrArg Subtype.val h))

/-- Restriction to the domain of the geometric trace distributions. -/
def restrict (P : LeviFactors m ζ K s A B) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (c : m.Center Z W) : singlePlaceSpan s A B →ₗ[ℂ]
      (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space where
  toFun f := ⟨onComponents M V f.val ∘ forgetHeight W V,
    almostCompact_restrict hV ((centralHeight W).2.2.2 V) c (P.mem hV c f)
      (fun i => (P.component i hV c f).1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction :
    (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space.subtype.comp (P.restrict hV c) =
      (LinearMap.pi fun x => LinearMap.proj (forgetHeight W V x)).comp
        ((almostCompact ζ K).subtype.comp (P.realize hV c)) := rfl

theorem compact_fibre (f : singlePlaceSpan s A B) (a : RealCharacterDual F (M.component i).G) :
    ∃ C : Set (M.ComponentPoints V (M.indices V i)), IsCompact C ∧
      C ⊆ {x | (M.height V i x).toAdd = a} ∧
      tsupport (fun x => (P.realize hV c f).val ⟨M.indices V i, x⟩) ∩
          {x | (M.height V i x).toAdd = a} ⊆
        (W.heightKernel i V : Set (M.ComponentPoints V (M.indices V i))) * C :=
  (P.component i hV c f).1.compact_fibre i hV c a

end LeviFactors

end Langlands.Stabilization.Geometric
