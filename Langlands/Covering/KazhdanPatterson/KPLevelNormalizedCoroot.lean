import Langlands.Covering.KazhdanPatterson.KPSteinbergCorootDefect
import Langlands.Covering.KazhdanPatterson.LevelNormalizedCocycle
import Langlands.Geometry.Building.DepthZero.GeneralLinear.Generation

/-! # Coroot lifts in level-normalized pullbacks of Steinberg pushouts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective sectionMap)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {r n : ℕ}

section LocalLifts

variable (τ : CentralTwoCocycle (GeneralLinear r F) A)

/-- The `n`-th power of the section at the transvection with parameter `(n : F)⁻¹ * t`.
It projects to the transvection with parameter `t` when `(n : F) ≠ 0` and equals
the identity when `(n : F) = 0`. -/
def kpLocalPowerRootLift (n : ℕ) {i j : Fin r} (hij : i ≠ j) (t : F) : τ.Extension :=
  sectionMap τ (transvectionUnit hij ((n : F)⁻¹ * t)) ^ n

/-- The word in local power root lifts that projects to the signed Weyl matrix at `a`
when `(n : F) ≠ 0`. It equals the identity when `(n : F) = 0`. -/
def kpLocalWeylRootLift (n : ℕ) {i j : Fin r} (hij : i ≠ j) (a : Fˣ) : τ.Extension :=
  kpLocalPowerRootLift τ n hij (a : F) *
    (kpLocalPowerRootLift τ n hij.symm (-((a⁻¹ : Fˣ) : F)) *
      kpLocalPowerRootLift τ n hij (a : F))

/-- The product of the Weyl words at `a` and `-1`. It projects to the coroot
matrix at `a` when `(n : F) ≠ 0` and equals the identity when `(n : F) = 0`. -/
def kpLocalCorootLift (n : ℕ) {i j : Fin r} (hij : i ≠ j) (a : Fˣ) : τ.Extension :=
  kpLocalWeylRootLift τ n hij a * kpLocalWeylRootLift τ n hij (-1)

end LocalLifts

section DeterminantOne

variable (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

local notation "P" => kpPullbackCocycle σ H c
local notation "S" => MonoidHom.ker (GeneralLinear.determinant.comp (projection P))

private def kpPullbackDetOneMap : S →* σ.Extension where
  toFun x := ⟨x.val.left, determinantEmbedding x.val.right⟩
  map_one' := NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · have hx : GeneralLinear.determinant x.val.right = 1 := x.property
      change x.val.left * y.val.left * P (x.val.right, y.val.right) =
        x.val.left * y.val.left * σ (determinantEmbedding x.val.right, determinantEmbedding y.val.right)
      simp [kpPullbackCocycle, twistedPullbackCocycle, hx]
    · exact map_mul determinantEmbedding x.val.right y.val.right

private theorem kpPullbackDetOneMap_injective : Function.Injective (kpPullbackDetOneMap σ H c) := by
  intro x y heq
  exact Subtype.ext (NormalizedTwoCocycle.Extension.ext
    (congrArg (fun z : σ.Extension => z.left) heq)
    (determinantEmbedding_injective (congrArg (fun z : σ.Extension => z.right) heq)))

private def detOneRootSection {i j : Fin r} (hij : i ≠ j) (t : F) : S :=
  ⟨sectionMap P (transvectionUnit hij t), by
    change GeneralLinear.determinant (transvectionUnit hij t) = 1
    apply Units.ext
    exact (SpecialLinearGroup.transvection hij t).property⟩

private def detOneWeylRoot {i j : Fin r} (hij : i ≠ j) (a : Fˣ) : S :=
  detOneRootSection σ H c hij ((n : F)⁻¹ * (a : F)) ^ n *
    (detOneRootSection σ H c hij.symm ((n : F)⁻¹ * (-((a⁻¹ : Fˣ) : F))) ^ n *
      detOneRootSection σ H c hij ((n : F)⁻¹ * (a : F)) ^ n)

private def detOneCoroot {i j : Fin r} (hij : i ≠ j) (a : Fˣ) : S :=
  detOneWeylRoot (n := n) σ H c hij a * detOneWeylRoot (n := n) σ H c hij (-1)

end DeterminantOne

section Steinberg

variable (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
  (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

local notation "C" => steinbergPushoutCocycle hc ρ
local notation "N" => CentralTwoCocycle.levelNormalizedCocycle C s
local notation "P" => kpPullbackCocycle N H c
local notation "S" => MonoidHom.ker (GeneralLinear.determinant.comp (projection P))
local notation "Φ" =>
  MonoidHom.comp (MulEquiv.toMonoidHom (CentralTwoCocycle.levelNormalizationEquiv C s)) (kpPullbackDetOneMap N H c)

private theorem map_detOneRootSection_pow (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (t : F) :
    Φ (detOneRootSection N H c hij ((n : F)⁻¹ * t) ^ n) =
      transvectionPowerLift n (projection_surjective C) (Fin.castSuccEmb.injective.ne hij) t := by
  rw [map_pow, transvectionPowerLift_eq_pow n (projection_surjective C)
    (C).ker_projection_le_center ((C).ker_projection_pow n hA) _ _ (Φ (detOneRootSection N H c hij _))]
  change determinantEmbedding (transvectionUnit hij ((n : F)⁻¹ * t)) =
    SpecialLinearGroup.transvection (Fin.castSuccEmb.injective.ne hij) ((n : F)⁻¹ * t)
  rw [show transvectionUnit hij ((n : F)⁻¹ * t) =
    GeneralLinear.transvectionUnit i j hij ((n : F)⁻¹ * t) from Units.ext rfl]
  exact determinantEmbedding_transvectionUnit hij _

private theorem map_detOneCoroot (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    Φ (detOneCoroot (n := n) N H c hij a) =
      rootCorootPowerLift n (projection_surjective C) (Fin.castSuccEmb.injective.ne hij) a := by
  rw [rootCorootPowerLift, ← rootWeylPowerLift_neg n (projection_surjective C) hn
    (C).ker_projection_le_center ((C).ker_projection_pow n hA)]
  simp only [detOneCoroot, detOneWeylRoot, rootWeylPowerLift, map_mul, map_detOneRootSection_pow hc ρ s H c hA]

/-- When `(n : F) ≠ 0` and every coefficient in `A` has `n`-th power `1`, the
multiplicative defect is the central image under `ρ` of the Steinberg defect on
the embedded root `(i.castSucc, j.castSucc)`. -/
theorem kpLevelNormalizedCorootLift_defect (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (a b : Fˣ) :
    kpLocalCorootLift P n hij a * kpLocalCorootLift P n hij b *
      (kpLocalCorootLift P n hij (a * b))⁻¹ =
        inl P (ρ (typeASteinbergDefect ⟨(i.castSucc, j.castSucc), Fin.castSuccEmb.injective.ne hij⟩ a b)) := by
  let α : TypeARoot (r + 1) := ⟨(i.castSucc, j.castSucc), Fin.castSuccEmb.injective.ne hij⟩
  let q := detOneCoroot (n := n) N H c hij
  let z : S := ⟨inl P (ρ (typeASteinbergDefect α a b)), by
    change GeneralLinear.determinant (projection P (inl P _)) = 1
    rw [NormalizedTwoCocycle.Extension.projection_inl, map_one]⟩
  have h : q a * q b * (q (a * b))⁻¹ = z := by
    apply ((CentralTwoCocycle.levelNormalizationEquiv C s).injective.comp
      (kpPullbackDetOneMap_injective N H c))
    change Φ (q a * q b * (q (a * b))⁻¹) = Φ z
    have hz : Φ z = inl C (ρ (typeASteinbergDefect α a b)) := by
      change CentralTwoCocycle.levelNormalizationEquiv C s ⟨_, determinantEmbedding 1⟩ = _
      rw [map_one]
      exact CentralTwoCocycle.levelNormalizationEquiv_inl C s _
    rw [hz, map_mul, map_mul, map_inv]
    dsimp only [q]
    rw [map_detOneCoroot hc ρ s H c hn hA, map_detOneCoroot hc ρ s H c hn hA,
      map_detOneCoroot hc ρ s H c hn hA,
      ← steinbergPushoutHom_kernel hc ρ]
    exact (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective C) hn
      (C).ker_projection_le_center ((C).ker_projection_pow n hA) (steinbergPushoutHom hc ρ)
      rfl α a b).symm
  exact congrArg Subtype.val h

end Steinberg

end Langlands.KazhdanPatterson
