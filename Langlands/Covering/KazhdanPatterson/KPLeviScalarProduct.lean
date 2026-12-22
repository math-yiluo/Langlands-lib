import Langlands.Covering.KazhdanPatterson.KPLeviScalarTest

/-! # Scalar spherical coefficients for a finite product of groups -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.UnitaryOccurrence
open scoped _root_.InnerProductSpace

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Group M]
  {π : M →* (E →L[ℂ] E)} {K : Subgroup M}

/-- Every group element has scalar matrix coefficients on the level-fixed space. -/
def HasScalarFixedPairs (π : M →* (E →L[ℂ] E)) (K : Subgroup M) : Prop :=
  ∀ g, ScalarOnFixedPairs π K g

theorem HasScalarCompression.fixedPairs [CompleteSpace E] (h : HasScalarCompression π K) :
    HasScalarFixedPairs π K := by
  intro g
  obtain ⟨b,hb⟩ := h.2 (heckeOp π K g) (heckeOp_mem g)
  refine ⟨b,fun x hx y hy => ?_⟩
  calc
    _ = ⟪(⟨y,hy⟩ : fixedSpace π K),heckeOp π K g ⟨x,hx⟩⟫_ℂ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨y,hy⟩ : fixedSpace π K)
        (π g x)).symm
    _ = _ := by rw [hb, smul_apply, inner_smul_right]; rfl

/-- An action intertwined on the same space inherits scalarity if its fixed
space is contained in the original fixed space. -/
theorem HasScalarFixedPairs.pullback {G : Type} [Group G] {ρ : G →* (E →L[ℂ] E)}
    {L : Subgroup G} (h : HasScalarFixedPairs π K) (f : G → M)
    (he : ∀ g, ρ g = π (f g)) (hl : fixedSpace ρ L ≤ fixedSpace π K) :
    HasScalarFixedPairs ρ L := by
  intro g
  obtain ⟨b,hb⟩ := h (f g)
  refine ⟨b,fun x hx y hy => ?_⟩
  rw [he]
  exact hb x (hl hx) y (hl hy)

/-- Scalarity on the fixed pairs of each factor implies scalarity on pairs
fixed by a common level, for every element of the product image. -/
theorem ScalarOnFixedPairs.of_product {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ι → Type} [∀ i, Group (G i)] (f : (∀ i, G i) →* M)
    (ρ : ∀ i, G i →* (E →L[ℂ] E)) (L : ∀ i, Subgroup (G i))
    (he : ∀ i z, π (f (Pi.mulSingle i z)) = ρ i z)
    (hl : ∀ i, fixedSpace π K ≤ fixedSpace (ρ i) (L i))
    (h : ∀ i, HasScalarFixedPairs (ρ i) (L i)) (g : ∀ i, G i) :
    ScalarOnFixedPairs π K (f g) := by
  let t (s : Finset ι) (i : ι) : G i := if i ∈ s then g i else 1
  suffices ht : ∀ s, ScalarOnFixedPairs π K (f (t s)) by
    simpa [t] using ht Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hz : t ∅ = 1 := by funext i; simp [t]
    rw [hz, map_one]
    exact ⟨1,fun x _ y _ => by rw [map_one,one_mul]; rfl⟩
  | @insert i s hi ih =>
    have hp : t (insert i s) = Pi.mulSingle i (g i) * t s := by
      funext j
      by_cases hj : j = i
      · subst j; simp [t,hi]
      · simp [t,hj]
    have hc (z : G i) : Pi.mulSingle i z * t s = t s * Pi.mulSingle i z := by
      funext j
      by_cases hj : j = i
      · subst j; simp [t,hi]
      · simp [Pi.mulSingle_eq_of_ne hj]
    obtain ⟨b,hb⟩ := h i (g i)
    obtain ⟨a,ha⟩ := ih
    refine ⟨b * a, fun x hx y hy => ?_⟩
    have hx' : π (f (t s)) x ∈ fixedSpace (ρ i) (L i) := by
      refine mem_fixedSpace.mpr fun z hz => ?_
      rw [← he, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hc, map_mul, map_mul,
        mul_apply_eq_comp, he, mem_fixedSpace.mp (hl i hx) z hz]
    rw [hp,map_mul,map_mul,mul_apply_eq_comp,he,hb _ hx' _ (hl i hy),ha _ hx _ hy,mul_assoc]

end Langlands.KazhdanPatterson
