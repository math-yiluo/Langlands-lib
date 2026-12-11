import Langlands.Representation.RealReductive.CartanImaginaryCoverSplit
import Langlands.Representation.RealReductive.CartanLeviCover
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.InducedCartanCharacterStatement
import Langlands.Representation.RealReductive.LeviWeylDiscriminant

/-! # The inducing character term on the imaginary Cartan cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hLie : ZeroLeviLieAlgebraStatement.{u, v})
  (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)

/-- The two Levi coordinates of a covered Cartan point give the compact
character value and the split character of its lifted exponential. The
discriminant factor is the norm of the imaginary Weyl denominator. -/
theorem inducingCharacterTerm_eq_of_cover_decomposition
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (Θδ : P.zeroLevi.zeroGroup → ℂ)
    (ν : P.ComplexDual) {η : R.rhoCover 𝔥 ΦI →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hDiff : R.IsRhoCoverDifferential 𝔥 ΦI η lam)
    (hν : ∀ (X : 𝔥) (Z : P.splitPart), ((X : R.lieAlgebra) : 𝔸) = (Z : 𝔸) →
      (Z : 𝔸) ∈ R.zeroGroupLieAlgebra → ν Z = lam X)
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ b : P.zeroLevi.rhoCover 𝔟 Ψ,
      (((b.val.1 : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) =
        (((e b : R.rhoCover 𝔥 ΦI).val.1 : R.zeroGroup) : G) ∧
      b.val.2 = (e b : R.rhoCover 𝔥 ΦI).val.2)
    (y : R.rhoCoverCompactPart 𝔥 ΦI) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) ∈ R.pSpace)
    (z : P.leviSubgroup)
    (hz : (z : G) = (((y : R.rhoCover 𝔥 ΦI) *
      rhoCoverExpOfRoots hR h𝔥 (Φ := ΦI) (fun _ hα => hΦ.isCartanRoot (Finset.mem_filter.mp hα).1) Y).val.1 : G)) :
    P.inducingCharacterTerm Θδ ν z =
      (‖R.weylDenominator 𝔥 ΦI y‖ : ℂ) * Θδ ((e.symm y).val.1 : P.zeroLevi.zeroGroup) *
        (η (rhoCoverExpOfRoots hR h𝔥 (fun _ hα => hΦ.isCartanRoot (Finset.mem_filter.mp hα).1) Y) : ℂ) := by
  let X := R.cartanZeroToCartan 𝔥 Y
  have hXY : ((X : R.lieAlgebra) : 𝔸) = (Y : 𝔸) := cartanInclusion_cartanZeroToCartan Y
  have hZ : (Y : 𝔸) ∈ P.splitPart := by
    rw [← hXY, hSplit]
    exact Submodule.mem_map_of_mem ⟨X.2, hY⟩
  let Z : P.splitPart := ⟨Y, hZ⟩
  let b := e.symm y
  have hb := he b
  rw [show e b = y from e.apply_symm_apply y] at hb
  let m₀ : P.zeroLeviSubgroup := b.val.1
  let m : P.leviSubgroup := ⟨m₀, m₀.2.1⟩
  have hm : (m : G) ∈ P.zeroLeviSubgroup := m₀.property
  have hExp : (P.splitPartExp Z : G) = R.exp (X : R.lieAlgebra) :=
    (P.coe_splitPartExp Z).trans (congrArg R.exp (Subtype.ext hXY.symm))
  have hProd : z = m * P.splitPartExp Z := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hExp, hz]
    change (y.val.val.1 : G) * ((rhoCoverExpOfRoots hR h𝔥 (Φ := ΦI)
      (fun _ hα => hΦ.isCartanRoot (Finset.mem_filter.mp hα).1) Y).val.1 : G) = (m₀ : G) * R.exp X
    rw [coe_rhoCoverExpOfRoots_base hR h𝔥, hb.1]
  have hCoord : P.splitCoord z = Z := hProd ▸ P.splitCoord_mul_splitPartExp hm Z
  have hM : P.zeroLeviPart z = m₀ :=
    Subtype.ext (hProd ▸ P.zeroLeviPart_mul_splitPartExp_of_mem hm Z)
  have hDisc : Real.sqrt |P.leviGroup.weylDiscriminant z| =
      ‖R.weylDenominator 𝔥 ΦI y‖ := by
    rw [P.leviGroup_weylDiscriminant, hM,
      ← P.zeroLeviWeylDenominator_eq hLie h𝔥 hSplit Φ b y hb.1 hb.2,
      norm_weylDenominator_eq_sqrt_abs_discriminant
        (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit).isThetaStableCartan
        (P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ)]
  have hMem : P.zeroLeviPart z ∈ P.zeroLevi.zeroGroup := hM ▸ b.val.1.val.property
  have hChar : (⟨P.zeroLeviPart z, hMem⟩ : P.zeroLevi.zeroGroup) =
      (b.val.1 : P.zeroLevi.zeroGroup) := Subtype.ext hM
  change (Real.sqrt |P.leviGroup.weylDiscriminant z| : ℂ) *
    (if hm : P.zeroLeviPart z ∈ P.zeroLevi.zeroGroup then Θδ ⟨_, hm⟩ else 0) *
      Complex.exp (ν (P.splitCoord z)) = _
  rw [dite_eq_left hMem, hChar, hDisc, hCoord, hν X Z hXY Y.2.2,
    coe_character_rhoCoverExp_of_isRhoCoverDifferential hR h𝔥 _ hDiff]

end Langlands.RealReductive.ParabolicPair
