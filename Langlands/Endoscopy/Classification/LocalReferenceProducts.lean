import Langlands.Endoscopy.Classification.LocalReferenceImage
import Langlands.Endoscopy.Classification.ComponentAubert
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Product tests and interchange of the two endoscopic factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable HarmonicAnalysis SimultaneousTransfer
open scoped Classical
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable

theorem TransferCoordinate.fixed (A : TransferCoordinate.{b,c,d})
    {q : A.stable.Q} (h : q ∈ A.projected) : q ∈ A.F.fixed (A.F.top A.e) := by
  obtain ⟨_,⟨y,rfl⟩,rfl⟩ := h
  exact y.property.1 _

namespace Transfers.ReferenceChart
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {s : A (B.P x).I}
    (C : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s)

private theorem tensor_sum {X Y : Type g} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (t : SchwartzBruhat (X × Y)) :
    ∃ (n : ℕ) (f : Fin n → SchwartzBruhat X) (g : Fin n → SchwartzBruhat Y),
      t = ∑ j, SchwartzBruhat.tensor (f j) (g j) := by
  obtain ⟨n,f,g,h⟩ := SchwartzBruhat.exists_tensor_expansion t
  refine ⟨n,f,g,?_⟩
  ext ⟨x,y⟩
  simpa using h x y

private theorem polarize {X : Type g} [TopologicalSpace X] (f g : SchwartzBruhat X) :
    SchwartzBruhat.tensor f g + SchwartzBruhat.tensor g f =
      SchwartzBruhat.tensor (f + g) (f + g) - SchwartzBruhat.tensor f f -
        SchwartzBruhat.tensor g g := by
  ext ⟨x,y⟩
  simp
  ring

abbrev ProductClasses := C.products ∩ (C.ambient.projected : Set C.ambient.stable.Q)

theorem generated_of_rectangular {X Y : Type g} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    (R : SchwartzBruhat (X × Y) →ₗ[ℂ] C.ambient.stable.Q)
    (onto : C.ambient.projected ≤ LinearMap.range R)
    (prod : ∀ f g, R (SchwartzBruhat.tensor f g) ∈ C.ProductClasses) :
    C.Generated := by
  intro q hq
  obtain ⟨t,rfl⟩ := onto hq
  obtain ⟨n,f,g,rfl⟩ := tensor_sum t
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (prod (f i) (g i))

theorem generated_of_exchange {X : Type g} [TopologicalSpace X] [T2Space X]
    (R : SchwartzBruhat (X × X) →ₗ[ℂ] C.ambient.stable.Q)
    (onto : C.ambient.projected ≤ LinearMap.range R)
    (τ : C.ambient.stable.Q ≃ₗ[ℂ] C.ambient.stable.Q)
    (aut : τ ∈ C.ambient.F.aut (C.ambient.F.top C.ambient.e))
    (swap : ∀ f g, τ (R (SchwartzBruhat.tensor f g)) = R (SchwartzBruhat.tensor g f))
    (square : ∀ f, R (SchwartzBruhat.tensor f f) ∈ C.ProductClasses) :
    C.Generated := by
  let V := Submodule.span ℂ C.ProductClasses
  have diag (f : SchwartzBruhat X) : R (SchwartzBruhat.tensor f f) ∈ V :=
    Submodule.subset_span (square f)
  have mixed (f g : SchwartzBruhat X) :
      R (SchwartzBruhat.tensor f g) + τ (R (SchwartzBruhat.tensor f g)) ∈ V := by
    rw [swap, ← map_add, polarize, map_sub, map_sub]
    exact V.sub_mem (V.sub_mem (diag (f + g)) (diag f)) (diag g)
  intro q hq
  have fixed : τ q = q := C.ambient.fixed hq τ aut
  have twice : q + τ q ∈ V := by
    obtain ⟨t,rfl⟩ := onto hq
    obtain ⟨n,f,g,rfl⟩ := tensor_sum t
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    exact V.sum_mem fun j _ => mixed (f j) (g j)
  rw [fixed, ← two_smul ℂ] at twice
  exact (V.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp twice

/-- The ordinary case uses connected tests on the two factors. In the
interchange case both factors are parametrized by the first one. -/
def ProductTests : Prop :=
  let X := ↥(B.group (D.choice x s).pos.key).identity
  let Y := ↥(B.group (D.choice x s).neg.key).identity
  (∃ R : SchwartzBruhat (X × Y) →ₗ[ℂ] C.ambient.stable.Q,
    C.ambient.projected ≤ LinearMap.range R ∧
      ∀ f g, R (SchwartzBruhat.tensor f g) ∈ C.ProductClasses) ∨
  (∃ (R : SchwartzBruhat (X × X) →ₗ[ℂ] C.ambient.stable.Q)
      (τ : C.ambient.stable.Q ≃ₗ[ℂ] C.ambient.stable.Q),
    C.ambient.projected ≤ LinearMap.range R ∧
    τ ∈ C.ambient.F.aut (C.ambient.F.top C.ambient.e) ∧
    (∀ f g, τ (R (SchwartzBruhat.tensor f g)) = R (SchwartzBruhat.tensor g f)) ∧
    ∀ f, R (SchwartzBruhat.tensor f f) ∈ C.ProductClasses)

theorem generated_of_productTests (h : C.ProductTests) : C.Generated := by
  rcases h with ⟨R,onto,prod⟩ | ⟨R,τ,onto,aut,swap,square⟩
  · exact C.generated_of_rectangular R onto prod
  · exact C.generated_of_exchange R onto τ aut swap square

end Transfers.ReferenceChart
end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

theorem overlapSpans_of_orbits
    (ho : ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
      x.G.Tempered x.ψ → ∀ s, ∃ Y : (L.transfer G.extension).OrderedCuts x s,
        Y.ReferenceTransfer) : L.OverlapSpans G :=
  fun x le co ht => Transfers.spansSupport_of_orbits (ho x le co ht)

theorem overlapSpans_of_image
    (ho : ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
      x.G.Tempered x.ψ → ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d}
        (L.transfer G.extension) x s, C.Generated) : L.OverlapSpans G :=
  fun x le co ht => Transfers.spansSupport_of_image (ho x le co ht)

def OverlapProducts : Prop :=
  ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
    x.G.Tempered x.ψ → ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d}
      (L.transfer G.extension) x s, C.ProductTests

theorem overlapSpans_of_products (h : L.OverlapProducts.{u,v,w,i,g,r,o,a,b,c,d} G) :
    L.OverlapSpans G := by
  apply L.overlapSpans_of_image.{u,v,w,i,g,r,o,a,b,c,d} G
  intro x le co ht s
  obtain ⟨C,hC⟩ := h x le co ht s
  exact ⟨C,C.generated_of_productTests hC⟩

theorem referenceTests_of_products {C : Comparisons W} (below : (L.componentClaims C).Below G)
    (early : L.ComponentEarly C G) (tests : L.TemperedGeneratorTests G)
    (h : L.OverlapProducts.{u,v,w,i,g,r,o,a,b,c,d} G) :
    (L.transfer G.extension).ReferenceTests G.degree :=
  L.referenceTests_of_letters G below early tests (L.overlapSpans_of_products G h)

end LocalSystem
end Langlands.Endoscopy.Classification
