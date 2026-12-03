import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.Representation.Geometric.IntersectionChamberCoordinates

/-! # Central scalar powers in the singleton blocks of an adjacent merge -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (blockIndex blockScalar_entry)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- In the ambient extension take a power of the unit-coefficient lift of a
block scalar, so the resulting element does not depend on the chosen lift
when the coefficient group is killed by that power. -/
def coverBlockScalarPower (e : ℕ) (a : Fin B.length → Fˣ) : σ.Extension :=
  (⟨1, B.blockScalar F a⟩ : σ.Extension) ^ e

/-- Every lift of the block scalar has the same power if the exponent
kills the coefficient group. -/
theorem pow_eq_coverBlockScalarPower_of_project_eq (e : ℕ) (he : ∀ x : A, x ^ e = 1)
    (a : Fin B.length → Fˣ) (x : σ.Extension) (hx : projection σ x = B.blockScalar F a) :
    x ^ e = coverBlockScalarPower B σ e a :=
  pow_eq_of_map_eq_of_central_kernel e (projection σ) σ.ker_projection_le_center
    (σ.ker_projection_pow e he) hx

/-- The power of a lifted block scalar is central in the covered Levi
of its shape when the power kills the coefficient group. -/
theorem coverBlockScalarPower_mem_center (e : ℕ) (he : ∀ x : A, x ^ e = 1)
    (a : Fin B.length → Fˣ) :
    ∃ z : Subgroup.center (leviPreimage B σ), z.val.val = coverBlockScalarPower B σ e a := by
  let x : σ.Extension := ⟨1, B.blockScalar F a⟩
  have hx : x ∈ leviPreimage B σ := ⟨B.blockScalarLevi F a, rfl⟩
  refine ⟨⟨⟨x ^ e, (leviPreimage B σ).pow_mem hx e⟩, ?_⟩, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  obtain ⟨l, hl⟩ := y.property
  have hp : projection σ (y.val * x * y.val⁻¹) = projection σ x := by
    rw [map_mul, map_mul, map_inv, ← hl]
    change B.leviEmbedding F l * B.leviEmbedding F (B.blockScalarLevi F a) *
      (B.leviEmbedding F l)⁻¹ = B.leviEmbedding F (B.blockScalarLevi F a)
    rw [← map_mul, ← map_inv, ← map_mul, ← B.blockScalarLevi_commute F a l, mul_assoc,
      mul_inv_cancel, mul_one]
  have h : (y.val * x * y.val⁻¹) ^ e = x ^ e :=
    pow_eq_coverBlockScalarPower_of_project_eq B σ e he a _ hp
  change y.val * x ^ e = x ^ e * y.val
  rw [conj_pow] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- A block scalar supported in a singleton of the adjacent merge is the
same matrix in the fine and merged shapes. -/
theorem blockScalar_mulSingle_eq_of_adjacentSingleton (k : ℕ) (hk : k + 1 < B.length)
    (i : Fin B.length) (hi₁ : i.val ≠ k) (hi₂ : i.val ≠ k + 1) (a : Fˣ) :
    B.blockScalar F (Pi.mulSingle i a) =
      (B.adjacentMerge k hk).blockScalar F (Pi.mulSingle (B.adjacentCollapse k hk i) a) := by
  classical
  have h (j : Fin B.length) :
      B.adjacentCollapse k hk j = B.adjacentCollapse k hk i ↔ j = i := by
    constructor
    · intro he
      rcases (B.adjacentCollapse_eq_iff k hk j i).mp he with he | he | he
      · exact he
      · exact (hi₂ he.2).elim
      · exact (hi₁ he.2).elim
    · rintro rfl
      rfl
  apply Units.ext
  ext x y
  simp only [blockScalar_entry, B.blockIndex_adjacentMerge]
  by_cases hx : blockIndex B x = i
  · simp only [hx, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hx, Pi.mulSingle_eq_of_ne (fun he => hx ((h _).mp he))]

/-- The lift of a fine singleton scalar, raised to the coefficient exponent,
also belongs to the centre of the adjacent covered Levi. -/
theorem coverBlockScalarPower_adjacentSingleton (e : ℕ) (he : ∀ x : A, x ^ e = 1)
    (k : ℕ) (hk : k + 1 < B.length) (i : Fin B.length)
    (hi₁ : i.val ≠ k) (hi₂ : i.val ≠ k + 1) (a : Fˣ) :
    ∃ z : Subgroup.center (leviPreimage (B.adjacentMerge k hk) σ),
      z.val.val = coverBlockScalarPower B σ e (Pi.mulSingle i a) := by
  obtain ⟨z, hz⟩ := coverBlockScalarPower_mem_center (B.adjacentMerge k hk) σ e he
    (Pi.mulSingle (B.adjacentCollapse k hk i) a)
  refine ⟨z, hz.trans ?_⟩
  unfold coverBlockScalarPower
  rw [blockScalar_mulSingle_eq_of_adjacentSingleton B k hk i hi₁ hi₂ a]

end Langlands.KazhdanPatterson
