import Langlands.Covering.KazhdanPatterson.KPPlaceSplitSections
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-!
# Replacing one local factor of a pure tensor

Let `F` be a function on the adelic cover that is a pure tensor: `F(x) = ∏ᶠ_j Φ_j(x_j)` for the
image `x` of every restricted family, with `Φ_j = 1` on the lifted level outside a finite set of
indices. Let `S` be a function on the local cover at `i` such that `F` and `S` transform in the
same way under the centre of that local cover (`D.IsCentrallyCompatible i F S`). Under this
hypothesis, for a point `x₀ = b_i` of the local cover at `i`, `placeSection i F x₀ S` is again a
pure tensor, with the factor at `i` replaced by `S` and scaled by `Φ_i(x₀)`
(`placeSection_coverMap_eq_finprod`); and if `F` is right invariant under the lifted levels away
from `T`, then `placeSection i F x₀ S` is right invariant under the lifted levels away from
`T ∪ {i}` (`placeSection_mul_liftedLevelAway`). Without the compatibility the formula fails, even
over the trivial group: for the central product of two copies of the cover `μ₂` of the trivial
group, `coverMap` being multiplication, take both factors of `F` constant `1` and `S` the sign
character at the first factor; the products `∏ᶠ_j (Φ with Φ_i replaced by S)_j(x_j)` at
`x = (-1, 1)` and `x = (1, -1)` differ, while the two families have the same image under
`coverMap`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

namespace RestrictedProductCocycleData

open Function

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A) [DecidableEq ι]

omit [DecidableEq ι] in
/-- The local factors of a restricted family are almost all in the lifted level, so a family of
local functions equal to `1` on the lifted level outside a finite set has a finite product. -/
theorem mulSupport_finite_of_eq_one {S₀ : Set ι} (hS₀ : S₀.Finite)
    {Φ : ∀ i, (D.localCocycle i).Extension → ℂ}
    (hΦ : ∀ j ∉ S₀, ∀ k ∈ D.liftedLevel j, Φ j k = 1) (x : D.RestrictedLocalCovers) :
    (mulSupport fun j => Φ j (x j)).Finite := by
  refine (hS₀.union (Filter.eventually_cofinite.mp x.eventually)).subset fun j hj => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hj (hΦ j h.1 _ h.2)

/-- An element of the image of the families trivial at `i` commutes with the image of the local
cover at `i`. -/
theorem coverMap_mem_localCommutant_of_eq_one {i : ι} {x : D.RestrictedLocalCovers}
    (hx : x i = 1) : D.coverMap x ∈ D.localCommutant i := by
  rw [mem_localCommutant]
  intro k
  change D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i k) * D.coverMap x =
    D.coverMap x * D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i k)
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro j
  change RestrictedProduct.mulSingle D.liftedLevel i k j * x j =
    x j * RestrictedProduct.mulSingle D.liftedLevel i k j
  by_cases h : j = i
  · subst h
    simp [hx]
  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ h]

variable {D}

/-- **The local factor at `i` of a place section of a pure tensor.** If
`F(x) = ∏ᶠ_j Φ_j(x_j)` with `Φ_j = 1` on the lifted level outside a finite set `S₀`, and `F` and
`S` are centrally compatible at `i`, then
`placeSection i F (b_i) S (x) = Φ_i(b_i) · ∏ᶠ_j (Φ with Φ_i replaced by S)_j(x_j)`. -/
theorem placeSection_coverMap_eq_finprod {i : ι} {S₀ : Set ι} (hS₀ : S₀.Finite)
    {Φ : ∀ j, (D.localCocycle j).Extension → ℂ}
    (hΦ : ∀ j ∉ S₀, ∀ k ∈ D.liftedLevel j, Φ j k = 1)
    {F : D.cocycle.Extension → ℂ} (hF : ∀ x, F (D.coverMap x) = ∏ᶠ j, Φ j (x j))
    {S : (D.localCocycle i).Extension → ℂ} (hFS : D.IsCentrallyCompatible i F S)
    (b x : D.RestrictedLocalCovers) :
    D.placeSection i F (b i) S (D.coverMap x) = Φ i (b i) * ∏ᶠ j, update Φ i S j (x j) := by
  set x' : D.RestrictedLocalCovers :=
    x * (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (x i))⁻¹ *
      RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i) with hx'
  have hx'i : x' i = b i := by
    simp [hx']
  have hx'j : ∀ j, j ≠ i → x' j = x j := fun j hj => by
    simp [hx', RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
  have hsplit : D.coverMap x' = D.coverMap (x *
      (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (x i))⁻¹) * D.localEmbedding i (b i) :=
    map_mul _ _ _
  rw [D.coverMap_eq_mul_localEmbedding x i,
    D.placeSection_mul_localEmbedding_eq hFS (D.coverMap_mul_inv_mulSingle_mem_localCommutant x i),
    ← hsplit, hF]
  -- the finite supports
  have hfin' : (mulSupport fun j => Φ j (x' j)).Finite := D.mulSupport_finite_of_eq_one hS₀ hΦ x'
  have hfinu : (mulSupport fun j => update Φ i S j (x j)).Finite := by
    refine ((D.mulSupport_finite_of_eq_one hS₀ hΦ x).insert i).subset fun j hj => ?_
    by_cases h : j = i
    · exact Or.inl h
    · refine Or.inr ?_
      change Φ j (x j) ≠ 1
      rwa [mem_mulSupport, update_of_ne h] at hj
  rw [← mul_finprod_cond_ne i hfin', ← mul_finprod_cond_ne i hfinu, hx'i, update_self]
  have hrest : (∏ᶠ (j) (_ : j ≠ i), Φ j (x' j)) = ∏ᶠ (j) (_ : j ≠ i), update Φ i S j (x j) :=
    finprod_congr fun j => finprod_congr fun hj => by rw [hx'j j hj, update_of_ne hj]
  rw [hrest]
  ring

/-- **Right invariance of a place section.** If `F` is right invariant under the lifted levels
away from `T` and `F`, `S` are centrally compatible at `i`, then `placeSection i F x₀ S` is right
invariant under the lifted levels away from `T ∪ {i}`. -/
theorem placeSection_mul_liftedLevelAway {i : ι} {T : Set ι} {F : D.cocycle.Extension → ℂ}
    (hF : ∀ y ∈ D.liftedLevelAway T, ∀ g, F (g * y) = F g)
    {x₀ : (D.localCocycle i).Extension} {S : (D.localCocycle i).Extension → ℂ}
    (hFS : D.IsCentrallyCompatible i F S) :
    ∀ y ∈ D.liftedLevelAway (insert i T), ∀ g,
      D.placeSection i F x₀ S (g * y) = D.placeSection i F x₀ S g := by
  intro y hy g
  obtain ⟨x, hxl, hx1, rfl⟩ := D.mem_liftedLevelAway_iff.mp hy
  have hyc : D.coverMap x ∈ D.localCommutant i := D.coverMap_mem_localCommutant_of_eq_one
    (hx1 i (Set.mem_insert i T))
  have hyT : D.coverMap x ∈ D.liftedLevelAway T :=
    D.mem_liftedLevelAway_iff.mpr ⟨x, hxl, fun j hj => hx1 j (Set.mem_insert_of_mem i hj), rfl⟩
  have hc := D.splitCommutant_mem i g
  have he : g * D.coverMap x =
      (D.splitCommutant i g * D.coverMap x) * D.localEmbedding i (D.splitLocal i g) := by
    conv_lhs => rw [← D.splitCommutant_mul_splitLocal i g]
    rw [mul_assoc, D.mem_localCommutant.mp hyc, ← mul_assoc]
  conv_rhs => rw [← D.splitCommutant_mul_splitLocal i g]
  rw [he, D.placeSection_mul_localEmbedding_eq hFS (mul_mem hc hyc),
    D.placeSection_mul_localEmbedding_eq hFS hc, mul_assoc, ← D.mem_localCommutant.mp hyc,
    ← mul_assoc, hF _ hyT]

end RestrictedProductCocycleData

end Langlands.KazhdanPatterson
