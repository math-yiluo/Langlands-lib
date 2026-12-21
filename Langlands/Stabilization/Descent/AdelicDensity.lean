import Langlands.GroupTheory.RestrictedProductLocalCharts
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The adelic quotient map in the density lemma -/

namespace Langlands.Stabilization.Descent

open Filter Set
open scoped RestrictedProduct

universe u v

/-- The component map at the finite places in restricted product coordinates. -/
def finitePlaceMap {ι : Type u} {G H : ι → Type v} [∀ i, Group (G i)] [∀ i, CommGroup (H i)]
    (K : ∀ i, Subgroup (G i)) (L : ∀ i, Subgroup (H i)) (φ : ∀ i, G i →* H i)
    (h : ∀ᶠ i in cofinite, φ i '' (K i : Set (G i)) = (L i : Set (H i))) :
    (Πʳ i, [G i, K i]) →* (Πʳ i, [H i, L i]) :=
  RestrictedProduct.mapAlongMonoidHom G H id tendsto_id φ
    (h.mono fun i hi _ hx => hi ▸ mem_image_of_mem (φ i) hx)

/-- MW VII.6.3 in restricted product coordinates. Local maps are open and
continuous, surjective at finite places and onto the integral levels almost
everywhere. Density of the archimedean projection of the global subgroup
suffices for surjectivity modulo that subgroup. -/
def AdelicDensityStatement : Prop :=
  ∀ {ι : Type u} (G H : ι → Type v) [∀ i, Group (G i)] [∀ i, CommGroup (H i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, IsTopologicalGroup (H i)]
    (K : ∀ i, Subgroup (G i)) (L : ∀ i, Subgroup (H i)) (φ : ∀ i, G i →* H i)
    (h : ∀ᶠ i in cofinite, φ i '' (K i : Set (G i)) = (L i : Set (H i)))
    (Garch Harch : Type v) [Group Garch] [CommGroup Harch]
    [TopologicalSpace Garch] [TopologicalSpace Harch]
    [IsTopologicalGroup Garch] [IsTopologicalGroup Harch]
    (a : Garch →* Harch) (Δ : Subgroup (Harch × (Πʳ i, [H i, L i]))),
    (∀ᶠ i in cofinite, IsOpen (K i : Set (G i))) →
    (∀ i, Continuous (φ i)) → (∀ i, IsOpenMap (φ i)) → (∀ i, Function.Surjective (φ i)) →
    Continuous a → IsOpenMap a → DenseRange (fun d : Δ => d.val.1) →
    IsOpenQuotientMap (finitePlaceMap K L φ h) ∧
    IsOpenQuotientMap ((QuotientGroup.mk' Δ).comp (a.prodMap (finitePlaceMap K L φ h)))

end Langlands.Stabilization.Descent
