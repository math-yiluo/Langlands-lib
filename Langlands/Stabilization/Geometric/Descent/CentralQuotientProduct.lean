import Langlands.Stabilization.Geometric.Descent.CentralQuotientLocalization
import Langlands.Stabilization.Geometric.Descent.AdelicQuotientLift
import Langlands.Stabilization.Geometric.Descent.CentralizerProduct
import Langlands.Stabilization.Geometric.LeviOrbitProduct

/-! # Restricted products for quotients by central induced tori -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global Filter
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.QuotientFrame

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    (W : GlobalCentralTorus H)

/-- The distinguished compact open subgroup is the image of the one upstairs. -/
def integral (v : FinitePlace F) (j : (H.localGroup (.inr v)).Index) :
    Subgroup ((localFamily W (.inr v)).component j).points :=
  (H.integral v j).map (rationalPoints.map (quotientAt (W.localTorus (.inr v)) j).map)

section Topology

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact OrbitalLift.component_secondCountable
  OrbitalLift.place_secondCountable OrbitalLift.place_locallyCompact

private theorem map_compactOpen {K : Type u} [Field K] [CharZero K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] [LocallyCompactSpace K]
    [SecondCountableTopology K] (C D : Component K) (q : C.G ⟶ D.G)
    (hs : Function.Surjective (rationalPoints.map q)) (U : Subgroup C.points)
    (hU : IsCompact (U : Set C.points) ∧ IsOpen (U : Set C.points)) :
    IsCompact (U.map (rationalPoints.map q) : Set D.points) ∧
      IsOpen (U.map (rationalPoints.map q) : Set D.points) := by
  have hc := Component.continuous_onPoints (C := C) (C' := D) q
  exact ⟨hU.1.image hc, (rationalPoints.map q).isOpenMap_of_sigmaCompact hs hc _ hU.2⟩

theorem compactOpen (v : FinitePlace F) (j : (H.localGroup (.inr v)).Index) :
    letI := ((localFamily W (.inr v)).component j).pointTopology
    IsCompact (integral W v j : Set ((localFamily W (.inr v)).component j).points) ∧
      IsOpen (integral W v j : Set ((localFamily W (.inr v)).component j).points) :=
  map_compactOpen ((H.localGroup (.inr v)).component j) ((localFamily W (.inr v)).component j)
    _ (quotientAt (W.localTorus (.inr v)) j).central.surjective _ (H.compactOpen v j)

end Topology

/-- The adelic projection has the prescribed coordinates. -/
theorem atPlace_map (v : Place F) (i : H.Index) (g : AdelicGroupPoints F (H.component i).G) :
    ((localizationAt W v).component i).atPlace
        (AdelicGroupPoints.map F _ _ (quotientAt W.toCentralTorus i).map g) =
      rationalPoints.map (quotientAt (W.localTorus v) ((H.localization v).index i)).map
        (((H.localization v).component i).atPlace g) := by
  have he := ((H.localization v).component i).mapHom_atPlace
    ((localizationAt W v).component i) (quotientAt W.toCentralTorus i).map g
  unfold ComponentLocalization.mapHom at he
  rw [localizationAt_map, Iso.inv_hom_id_assoc] at he
  exact he.symm

/-- The local images of the distinguished subgroups give exactly the restriction
on the quotient tuple coming from the adelic scheme. -/
theorem restricted (i : H.Index)
    (x : ∀ v, ((localFamily W v).component ((H.localization v).index i)).points) :
    (∃ y : AdelicGroupPoints F (quotientAt W.toCentralTorus i).group,
      ∀ v, ((localizationAt W v).component i).atPlace y = x v) ↔
    ∀ᶠ v : FinitePlace F in cofinite,
      x (.inr v) ∈ integral W v ((H.localization (.inr v)).index i) := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := (quotientAt W.toCentralTorus i).central.adelic_surjective y
    have hg := ((H.identification i).restricted
      (fun v => ((H.localization v).component i).atPlace g)).mp ⟨g, fun _ => rfl⟩
    filter_upwards [hg] with v hv
    exact ⟨_, hv, (atPlace_map W (.inr v) i g).symm.trans (hy (.inr v))⟩
  · intro hx
    let U : ∀ v : Place F, Subgroup ((H.localGroup v).component
        ((H.localization v).index i)).points
      | .inl _ => ⊤
      | .inr v => H.integral v ((H.localization (.inr v)).index i)
    let p := fun v => rationalPoints.map
      (quotientAt (W.localTorus v) ((H.localization v).index i)).map
    have hl (v : Place F) : ∃ a, p v a = x v ∧ (x v ∈ (U v).map (p v) → a ∈ U v) := by
      by_cases h : x v ∈ (U v).map (p v)
      · obtain ⟨a, ha, he⟩ := h
        exact ⟨a, he, fun _ => ha⟩
      · obtain ⟨a, ha⟩ := (quotientAt (W.localTorus v)
          ((H.localization v).index i)).central.surjective (x v)
        exact ⟨a, ha, fun h' => (h h').elim⟩
    choose a ha hU using hl
    obtain ⟨g, hg⟩ := ((H.identification i).restricted a).mpr
      (hx.mono fun v hv => hU (.inr v) hv)
    refine ⟨AdelicGroupPoints.map F _ _ (quotientAt W.toCentralTorus i).map g, fun v => ?_⟩
    rw [atPlace_map, hg]
    exact ha v

/-- Reindex the adelic models by the tuples of local component indices. -/
def product : ∀ j : ∀ v, (H.localGroup v).Index,
    RestrictedComponent (fun v => (localFamily W v).component (j v)) :=
  Equiv.piCongrLeft (fun j : ∀ v, (H.localGroup v).Index => RestrictedComponent
    (fun v => (localFamily W v).component (j v))) (Equiv.ofBijective _ H.components)
    (fun i => SingleComponent.product (fun v => (localizationAt W v).component i))

theorem product_eq (i : H.Index) :
    product W (fun v => (H.localization v).index i) =
      SingleComponent.product (fun v => (localizationAt W v).component i) :=
  Equiv.piCongrLeft_apply_apply (fun j : ∀ v, (H.localGroup v).Index => RestrictedComponent
    (fun v => (localFamily W v).component (j v))) (Equiv.ofBijective _ H.components)
    (fun k => SingleComponent.product (fun v => (localizationAt W v).component k)) i

private def identifyProduct {C : Component F} {D : ∀ v : Place F, Component (AtPlace F v)}
    (l : ∀ v, ComponentLocalization C (D v))
    (U : ∀ v : FinitePlace F, Subgroup (D (.inr v)).points)
    (hr : ∀ x : ∀ v, (D v).points,
      (∃ y : AdelicGroupPoints F C.G, ∀ v, (l v).atPlace y = x v) ↔
        ∀ᶠ v : FinitePlace F in cofinite, x (.inr v) ∈ U v) :
    ProductIdentification C l (SingleComponent.product l) U where
  iso := Iso.refl _
  specializes v := by
    ext
    simp [SingleComponent.product]
  injective := SingleComponent.injective_atPlace l
  restricted := hr

/-- Realize the quotient restricted product using the adelic base change of
the quotient component. -/
def identification (i : H.Index) :
    ProductIdentification ((multiple W.toCentralTorus).component i)
      (fun v => (localizationAt W v).component i)
      (product W (fun v => (H.localization v).index i))
      (fun v => integral W v ((H.localization (.inr v)).index i)) := by
  rw [product_eq]
  exact identifyProduct (fun v => (localizationAt W v).component i) _ (restricted W i)

/-- The quotient global K-group, with the same global and local indices
and distinguished subgroups given by local projection. -/
def global : GlobalKGroup F where
  toKFamily := family (G := H.toKFamily) W.toCentralTorus
  localGroup := localFamily W
  localization := localizationAt W
  components := H.components
  onto := H.onto
  oneToOne := H.oneToOne
  integral := integral W
  compactOpen := compactOpen W
  product := product W
  identification := identification W

/-- Projection of a global K-group by its specified induced central torus. -/
def globalExtension : GlobalCentralExtension H (global W) where
  toCentralExtension := extension W.toCentralTorus
  globalKernel := W
  kernel_eq := rfl
  localExtension v := extension (W.localTorus v)
  localKernel_eq _ := rfl
  localizes v i := ⟨rfl, by
    rw [eqToHom_refl, Category.comp_id]
    exact (localizationAt_map W v i).symm⟩

@[simp] theorem globalExtension_kernel : (globalExtension W).globalKernel = W := rfl

end Langlands.Stabilization.Geometric.Descent.QuotientFrame
