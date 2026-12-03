import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Group.GL.OneBlockShape

/-! # Agreement of cover homomorphisms on determinant-power subgroups -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective range_inl_eq_ker_projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uG

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A]
  {r e : ℕ} (hr : 0 < r) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

include hr he hexp

/-- A character into the coefficient group of exponent dividing `e` is trivial on matrices
with determinant an `e`-th power. -/
theorem character_trivial_on_determinantPowerSubgroup (χ : GeneralLinear r F →* A)
    {g : GeneralLinear r F} (hg : g ∈ determinantPowerSubgroup e r F) : χ g = 1 := by
  let B := oneBlock r hr
  let j : Fin B.length := ⟨0, Nat.zero_lt_one⟩
  let χB : B.Levi F →* A := χ.comp (Pi.evalMonoidHom (fun _ : Fin B.length => GeneralLinear r F) j)
  let y : BlockPowerLevi B e F := fun _ => ⟨g, hg⟩
  exact DFunLike.congr_fun (blockPowerInclusion_character_eq_one B e he hexp χB) y

variable {G : Type uG} [Group G]
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (τ : CentralTwoCocycle G A)

/-- Two homomorphisms between central extensions over the same base map that agree on the
coefficient subgroup agree on the entire determinant-power preimage of the source. -/
theorem coverHom_eq_on_determinantPowerPreimage
    (f g : σ.Extension →* τ.Extension)
    (hproj : ∀ x, projection τ (f x) = projection τ (g x))
    (hcoeff : ∀ a, f (inl σ a) = g (inl σ a))
    {x : σ.Extension} (hx : x ∈ determinantPowerPreimage σ e) : f x = g x := by
  let χE : σ.Extension →* A :=
    { toFun := fun y => (f y).left / (g y).left
      map_one' := by simp
      map_mul' := fun y z => by
        have hy : (f y).right = (g y).right := hproj y
        have hz : (f z).right = (g z).right := hproj z
        rw [map_mul f, map_mul g]
        change ((f y).left * (f z).left * τ ((f y).right, (f z).right)) /
            ((g y).left * (g z).left * τ ((g y).right, (g z).right)) = _
        rw [hy, hz, mul_div_mul_right_eq_div, div_mul_div_comm] }
  have hker : (projection σ).ker ≤ χE.ker := by
    intro y hy
    rw [← range_inl_eq_ker_projection] at hy
    obtain ⟨a, rfl⟩ := hy
    change (f (inl σ a)).left / (g (inl σ a)).left = 1
    rw [hcoeff, div_self']
  let χ := (projection σ).liftOfSurjective (projection_surjective σ) ⟨χE, hker⟩
  have hχ (y : σ.Extension) : χ (projection σ y) = χE y := by
    simp only [χ, MonoidHom.liftOfRightInverse_comp_apply]
  have hχx : χ (projection σ x) = 1 :=
    character_trivial_on_determinantPowerSubgroup hr he hexp χ hx
  rw [hχ] at hχx
  exact NormalizedTwoCocycle.Extension.ext (div_eq_one.mp hχx) (hproj x)

end Langlands.KazhdanPatterson
