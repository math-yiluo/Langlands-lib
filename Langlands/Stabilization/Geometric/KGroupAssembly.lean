import Langlands.Stabilization.Geometric.Descent.SingleComponent

/-! # Assembling the local product of a K-family -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global
open Langlands.Stabilization.Geometric.Descent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace KGroupAssembly

variable (A : KFamily F) (L : ∀ v : Place F, LocalKGroup (AtPlace F v))
    (l : ∀ v, Localization A.toMultipleGroup (L v).toMultipleGroup)
    (h : Function.Bijective (fun i v => (l v).index i))

/-- Extend a finite tuple by the coordinates of any fixed global component. -/
theorem onto (hs : Function.Surjective (fun i v => (l v).index i)) (V : Finset (Place F)) :
    Function.Surjective (fun i => (fun v : V => (l v.val).index i) : A.Index → LocalIndices L V) := by
  classical
  intro x
  obtain ⟨i₀⟩ := A.nonempty
  let j : ∀ v, (L v).Index := fun v => if hv : v ∈ V then x ⟨v, hv⟩ else (l v).index i₀
  obtain ⟨i, hi⟩ := hs j
  refine ⟨i, funext fun v => (congrFun hi v.val).trans ?_⟩
  exact dite_eq_left v.property

/-- The infinite coordinates suffice for injectivity when the finite factors are singletons. -/
theorem oneToOne (hi : Function.Injective (fun i v => (l v).index i))
    (hf : ∀ v : FinitePlace F, Subsingleton (L (.inr v)).Index)
    (V : Finset (Place F)) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    Function.Injective (fun i => (fun v : V => (l v.val).index i) : A.Index → LocalIndices L V) := by
  intro i j hij
  apply hi
  funext v
  cases v with
  | inl w => exact congrFun hij ⟨.inl w, hV w⟩
  | inr v => exact (hf v).elim _ _

/-- Reindex the base changes to the adele ring by tuples of local indices. -/
def product : ∀ j : ∀ v, (L v).Index, RestrictedComponent (fun v => (L v).component (j v)) :=
  Equiv.piCongrLeft (fun j : ∀ v, (L v).Index =>
    RestrictedComponent (fun v => (L v).component (j v))) (Equiv.ofBijective _ h)
    (fun i => SingleComponent.product (fun v => (l v).component i))

theorem product_eq (i : A.Index) : product A L l h (fun v => (l v).index i) =
    SingleComponent.product (fun v => (l v).component i) :=
  Equiv.piCongrLeft_apply_apply (fun j : ∀ v, (L v).Index =>
    RestrictedComponent (fun v => (L v).component (j v))) (Equiv.ofBijective _ h)
    (fun k => SingleComponent.product (fun v => (l v).component k)) i

private def canonicalIdentification {C : Component F} {D : ∀ v : Place F, Component (AtPlace F v)}
    (b : ∀ v, ComponentLocalization C (D v))
    (U : ∀ v : FinitePlace F, Subgroup (D (.inr v)).points)
    (hr : ∀ x : ∀ v, (D v).points,
      (∃ y : AdelicGroupPoints F C.G, ∀ v, (b v).atPlace y = x v) ↔
        ∀ᶠ v : FinitePlace F in cofinite, x (.inr v) ∈ U v) :
    ProductIdentification C b (SingleComponent.product b) U where
  iso := Iso.refl _
  specializes v := by
    ext
    simp [SingleComponent.product]
  injective := SingleComponent.injective_atPlace b
  restricted := hr

/-- Give a K-family its global structure using the bijection of indices and the image
criterion for each component. The local groups and all their compact opens are retained. -/
def assemble (hf : ∀ v : FinitePlace F, Subsingleton (L (.inr v)).Index)
    (U : ∀ (v : FinitePlace F) (j : (L (.inr v)).Index), Subgroup ((L (.inr v)).component j).points)
    (hU : ∀ v j,
      letI := ((L (.inr v)).component j).pointTopology
      IsCompact (U v j : Set ((L (.inr v)).component j).points) ∧
        IsOpen (U v j : Set ((L (.inr v)).component j).points))
    (hr : ∀ (i : A.Index) (x : ∀ v, ((L v).component ((l v).index i)).points),
      (∃ y : AdelicGroupPoints F (A.component i).G, ∀ v, ((l v).component i).atPlace y = x v) ↔
        ∀ᶠ v : FinitePlace F in cofinite, x (.inr v) ∈ U v ((l (.inr v)).index i)) :
    GlobalKGroup F where
  toKFamily := A
  localGroup := L
  localization := l
  components := h
  onto := onto A L l h.2
  oneToOne := oneToOne A L l h.1 hf
  integral := U
  compactOpen := hU
  product := product A L l h
  identification i := by
    rw [product_eq]
    exact canonicalIdentification (fun v => (l v).component i) _ (hr i)

end KGroupAssembly

namespace GlobalKGroup

variable (H : GlobalKGroup F)

/-- Replace finitely many families of compact open subgroups, preserving the scheme
isomorphisms and all chosen localization maps. -/
def withIntegral
    (U : ∀ (v : FinitePlace F) (j : (H.localGroup (.inr v)).Index),
      Subgroup ((H.localGroup (.inr v)).component j).points)
    (hU : ∀ v j,
      letI := ((H.localGroup (.inr v)).component j).pointTopology
      IsCompact (U v j : Set ((H.localGroup (.inr v)).component j).points) ∧
        IsOpen (U v j : Set ((H.localGroup (.inr v)).component j).points))
    (he : ∀ᶠ v in cofinite, ∀ j, U v j = H.integral v j) : GlobalKGroup F where
  toKFamily := H.toKFamily
  localGroup := H.localGroup
  localization := H.localization
  components := H.components
  onto := H.onto
  oneToOne := H.oneToOne
  integral := U
  compactOpen := hU
  product := H.product
  identification i := {
    iso := (H.identification i).iso
    specializes := (H.identification i).specializes
    injective := (H.identification i).injective
    restricted := by
      intro x
      refine ((H.identification i).restricted x).trans ?_
      constructor
      · intro hx
        filter_upwards [he, hx] with v hv hmem
        rw [hv]
        exact hmem
      · intro hx
        filter_upwards [he, hx] with v hv hmem
        rwa [hv] at hmem }

end GlobalKGroup

end Langlands.Stabilization.Geometric
