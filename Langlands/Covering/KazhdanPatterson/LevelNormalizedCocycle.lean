import Langlands.Covering.KazhdanPatterson.AdelicCocycle
import Langlands.GroupTheory.CocycleMap

/-! # Cocycle coordinates adapted to a homomorphism from a subgroup to the extension -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl sectionMap)

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A]

/-- The central coboundary of a normalized cochain. -/
def cochainCoboundary (b : G → A) (hb : b 1 = 1) : CentralTwoCocycle G A where
  toFun p := b p.1 * b p.2 / b (p.1 * p.2)
  cocycle g h j := by
    change b (g * h) * b j / b (g * h * j) * (b g * b h / b (g * h)) =
      b h * b j / b (h * j) * (b g * b (h * j) / b (g * (h * j)))
    rw [mul_assoc g h j]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  normalized := by simp [hb]

variable (σ : CentralTwoCocycle G A) {K : Subgroup G} (s : K →* σ.Extension)

/-- Extend the coefficient coordinate of the homomorphism `s` to a normalized cochain by one
outside `K`. No condition on the projection of `s` is assumed here. -/
noncomputable def levelCochain (g : G) : A := by
  classical
  exact if hg : g ∈ K then (s ⟨g, hg⟩).left else 1

@[simp]
theorem levelCochain_of_mem (g : K) : levelCochain σ s g.val = (s g).left := by
  classical
  simp [levelCochain, g.property]

@[simp]
theorem levelCochain_one : levelCochain σ s 1 = 1 := by
  change levelCochain σ s (↑(1 : K)) = (1 : σ.Extension).left
  rw [levelCochain_of_mem, map_one]

/-- The change of coordinates of `σ` by the normalized cochain read from `s`. When `s` projects to
the inclusion of `K`, it is the cocycle of the section agreeing with `s` on `K` and is trivial
on `K` (`levelNormalizedCocycle_one_of_mem`). -/
noncomputable def levelNormalizedCocycle : CentralTwoCocycle G A :=
  (cochainCoboundary (levelCochain σ s) (levelCochain_one σ s)).pointwiseMul σ

@[simp]
theorem levelNormalizedCocycle_apply (g h : G) :
    levelNormalizedCocycle σ s (g, h) =
      levelCochain σ s g * levelCochain σ s h / levelCochain σ s (g * h) * σ (g, h) := rfl

theorem levelNormalizedCocycle_one_of_mem (hs : ∀ g : K, (s g).right = g.val) (g h : K) :
    levelNormalizedCocycle σ s (g.val, h.val) = 1 := by
  have hm := congrArg NormalizedTwoCocycle.Extension.left (s.map_mul g h)
  change (s (g * h)).left = (s g).left * (s h).left * σ ((s g).right, (s h).right) at hm
  rw [hs, hs] at hm
  rw [levelNormalizedCocycle_apply, ← Subgroup.coe_mul, levelCochain_of_mem,
    levelCochain_of_mem, levelCochain_of_mem]
  rw [hm, div_eq_mul_inv, mul_inv_rev]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- The map from the new coordinates to the original extension multiplies by the level cochain. -/
noncomputable def levelNormalizationMapData :
    NormalizedTwoCocycle.MapData (levelNormalizedCocycle σ s) σ
      (MonoidHom.id A) (MonoidHom.id G) where
  cochain := levelCochain σ s
  equivariant _ _ := rfl
  compatible g h := by
    change levelNormalizedCocycle σ s (g, h) * levelCochain σ s (g * h) =
      levelCochain σ s g * levelCochain σ s h * σ (g, h)
    rw [levelNormalizedCocycle_apply, mul_right_comm (a := _ / _), div_mul_cancel]

/-- The adapted coordinates give the same central extension. -/
noncomputable def levelNormalizationEquiv : (levelNormalizedCocycle σ s).Extension ≃* σ.Extension :=
  (levelNormalizationMapData σ s).toMulEquiv Function.bijective_id Function.bijective_id

@[simp]
theorem levelNormalizationEquiv_right (x : (levelNormalizedCocycle σ s).Extension) :
    (levelNormalizationEquiv σ s x).right = x.right := rfl

@[simp]
theorem levelNormalizationEquiv_inl (a : A) :
    levelNormalizationEquiv σ s (inl (levelNormalizedCocycle σ s) a) = inl σ a :=
  (levelNormalizationMapData σ s).toMonoidHom_inl a

@[simp]
theorem levelNormalizationEquiv_sectionMap (hs : ∀ g : K, (s g).right = g.val) (g : K) :
    levelNormalizationEquiv σ s (sectionMap (levelNormalizedCocycle σ s) g.val) = s g := by
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 * levelCochain σ s g.val = (s g).left
    rw [one_mul, levelCochain_of_mem]
  · exact (hs g).symm

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

/-- A family of homomorphisms from the levels that project to the level inclusions supplies
adapted cocycles for the restricted product. -/
noncomputable def RestrictedProductCocycleData.ofLevelSplittings {ι A : Type*} [CommGroup A]
    {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
    (σ : ∀ i, CentralTwoCocycle (G i) A) (s : ∀ i, K i →* (σ i).Extension)
    (hs : ∀ i (g : K i), (s i g).right = g.val) : RestrictedProductCocycleData K A where
  localCocycle i := (σ i).levelNormalizedCocycle (s i)
  trivialOn i := (σ i).levelNormalizedCocycle_one_of_mem (s i) (hs i)

end Langlands.KazhdanPatterson
