import Langlands.Stabilization.Geometric.LeviProductSupport
import Langlands.Stabilization.Geometric.LeviPointwise

/-! # Unrestricted product tests and restriction to the central height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u t

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {TV : GeometricTests ζ V} {H : V → Type t}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

/-- Local function spaces whose products, after restriction, are tests of `TV`. -/
structure FullTestProducts (TV : GeometricTests ζ V) (H : V → Type t)
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] where
  r : ∀ i : V, H i →ₗ[ℂ] ((G.localGroup i.val).toMultipleGroup.points → ℂ)
  faithful : ∀ i, Function.Injective (r i)
  mem : ∀ f, domainProduct (fun i => pullFactor Z i (r i)) f ∈ TV.space

namespace FullTestProducts

variable (D : FullTestProducts TV H)

theorem points_nonempty (G : GlobalKGroup F) (i : V) :
    Nonempty (G.localGroup i.val).toMultipleGroup.points :=
  ⟨⟨(G.localGroup i.val).nonempty.some, 1⟩⟩

attribute [local instance] points_nonempty

/-- The algebraic product span on all tuples, before imposing a height condition. -/
def space : Submodule ℂ ((∀ i : V, (G.localGroup i.val).toMultipleGroup.points) → ℂ) :=
  products (orbitalProduct D.r) (fun _ => True)

def prod : MultilinearMap ℂ H D.space :=
  (orbitalProduct D.r).codRestrict D.space (fun _ => product_mem trivial)

def evaluation : ProductEvaluation D.prod (fun i => (G.localGroup i.val).toMultipleGroup.points) where
  atPlace := D.r
  faithful := D.faithful
  evaluate := D.space.subtype
  product := fun f x => orbitalProduct_apply D.r f x

def onDomain : MultilinearMap ℂ H TV.space :=
  (domainProduct (fun i => pullFactor Z i (D.r i))).codRestrict TV.space D.mem

/-- The restriction is pointwise, with no choice of an extension from the domain. -/
def restrict : D.space →ₗ[ℂ] TV.space :=
  let R : ((∀ i : V, (G.localGroup i.val).toMultipleGroup.points) → ℂ) →ₗ[ℂ]
      (Z.Domain V → ℂ) := LinearMap.pi fun x => LinearMap.proj fun i => ⟨x.1 i, x.2.val i⟩
  have h : D.space ≤ TV.space.comap R := by
    apply products_le.mpr
    intro f _
    exact D.mem f
  (R.comp D.space.subtype).codRestrict TV.space (fun x => h x.property)

theorem restrict_apply (f : D.space) (x : Z.Domain V) :
    (D.restrict f).val x = f.val (fun i => ⟨x.1 i, x.2.val i⟩) := rfl

theorem restrict_prod (f : ∀ i, H i) : D.restrict (D.prod f) = D.onDomain f := rfl

theorem map_products (Q : (∀ i, H i) → Prop) :
    (products D.prod Q).map D.restrict = products D.onDomain Q := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    exact products_le.mpr fun f hf => product_mem hf
  · apply products_le.mpr
    exact fun f hf => Submodule.mem_map.mpr ⟨D.prod f, product_mem hf, D.restrict_prod f⟩

variable (C J : ∀ i, Submodule ℂ (H i)) {S : V → Type*}
  [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)] (σ : ∀ i, H i →ₗ[ℂ] S i)

theorem map_twoPlaceZero :
    (twoPlaceZero D.prod C Set.univ J).map D.restrict =
      products D.onDomain (fun f => AtTwo C f ∧ ∀ i, f i ∈ J i) := by
  rw [D.evaluation.twoPlaceZero_eq C J, D.map_products]

theorem map_twoPlaceZero_unstable :
    (twoPlaceZero D.prod C Set.univ J ⊓ LinearMap.ker (D.evaluation.tensorTransfer σ) :
      Submodule ℂ D.space).map D.restrict =
      products D.onDomain (fun f => AtTwo C f ∧ (∀ i, f i ∈ J i) ∧ HasUnstable σ f) := by
  rw [D.evaluation.twoPlaceZero_inf_ker C J σ _ (D.evaluation.tensorTransfer_product σ),
    D.map_products]

variable {s : Finset V} {K : ∀ i, Submodule ℂ (H i)} {A : Type*} (E : EpsilonData s K A)
  {Q : (∀ i, H i) → Prop} (L : A → TV.space →ₗ[ℂ] ℂ)
  (hs : ∀ f, Q f → E.Allowed f ∧ E.SplitsAt f (fun x => L x (D.onDomain f)))

include hs in
theorem localized (t : D.space) (ht : t ∈ products D.prod Q) (x : A) :
    L x (D.restrict t) = E.localized D.evaluation t x :=
  E.localized_eq D.evaluation Q _ rfl (fun y => (L y).comp D.restrict) hs t ht x

include hs in
/-- Independence from all choices of expression or lift with the same restriction,
at the global distribution arguments. -/
theorem localized_congr {t t' : D.space} (ht : t ∈ products D.prod Q)
    (ht' : t' ∈ products D.prod Q) (he : D.restrict t = D.restrict t') :
    E.localized D.evaluation t = E.localized D.evaluation t' := by
  funext x
  rw [← D.localized E L hs t ht, ← D.localized E L hs t' ht', he]

end FullTestProducts
end Langlands.Stabilization.Geometric
