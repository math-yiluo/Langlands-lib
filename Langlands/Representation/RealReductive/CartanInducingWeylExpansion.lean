import Langlands.Representation.RealReductive.CartanInducingCharacterTerm
import Langlands.Representation.RealReductive.CartanLeviCoverWeyl

/-! # The Weyl expansion of the inducing term on the imaginary cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hLie : ZeroLeviLieAlgebraStatement.{u, v})
  (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "h𝔟" => IsCompactCartan.isThetaStableCartan P.zeroLevi
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "hI" => connectedRealPointsInnerType 𝔸 G R hR
local notation "NM" => Subgroup.normalizer (P.zeroLevi.cartanSubgroup 𝔟 : Set P.zeroLevi.zeroGroup)

variable (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)

private theorem cartanRoot_of_mem_filter_imaginary (α : 𝔥 →ₗ[ℝ] ℂ)
    (hα : α ∈ ΦI) : R.IsCartanRoot 𝔥 α :=
  (Finset.mem_filter.mp hα).2.1

local notation "hRoots" => cartanRoot_of_mem_filter_imaginary (R := R) (Φ := Φ)

/-- The inducing term restricted to the attaching Cartan. -/
def inducingCharacterTermOnCartan (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    (h : R.cartanSubgroup 𝔥) : ℂ :=
  P.inducingCharacterTerm Θδ ν ⟨h, cartanSubgroup_mem_leviSubgroup hSplit h⟩

/-- After removal of the split exponential, a regular imaginary lift projects
to a regular point of the compact Levi cover. -/
theorem mem_zeroLeviCoverRegularSet_of_mul_split
    (b : P.zeroLevi.rhoCover 𝔟 Ψ) (y x : R.rhoCover 𝔥 ΦI)
    (hb : (b.val.1 : G) = (y.val.1 : G)) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) ∈ R.pSpace)
    (hxy : x = y * rhoCoverExpOfRoots hR h𝔥 hRoots Y) (hx : x ∈ R.rhoCoverRegularSet 𝔥 ΦI) :
    b ∈ P.zeroLevi.rhoCoverRegularSet 𝔟 Ψ := by
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
  have him := (Finset.mem_filter.mp hα).2
  have he : R.cartanRootCharacter 𝔥 α x.val.1 = R.cartanRootCharacter 𝔥 α y.val.1 := by
    rw [hxy]
    change R.cartanRootCharacter 𝔥 α (y.val.1 * (rhoCoverExpOfRoots hR h𝔥 hRoots Y).val.1) = _
    rw [map_mul, cartanRootCharacter_rhoCoverExp_base_eq_one_of_imaginary hR h𝔥 hRoots him Y hY,
      mul_one]
  rw [P.zeroLeviCartanRootCharacter_eq hLie h𝔥 hSplit him b.val.1 y.val.1 hb, ← he]
  exact hx α hα

/-- A signed Weyl expansion of the compact Levi numerator extends to the
inducing term, with the exponent supplied by the same character on the
lifted split factor. -/
theorem inducingCharacterTermOnCartan_weylExpansion (hM : P.zeroLevi.IsInnerType)
    (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    {ψ : R.rhoCover 𝔥 ΦI →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hDiff : R.IsRhoCoverDifferential 𝔥 ΦI ψ lam)
    (hν : ∀ (X : 𝔥) (Z : P.splitPart), ((X : R.lieAlgebra) : 𝔸) = (Z : 𝔸) →
      (Z : 𝔸) ∈ R.zeroGroupLieAlgebra → ν Z = lam X)
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ b : P.zeroLevi.rhoCover 𝔟 Ψ,
      (b.val.1 : G) = ((e b : R.rhoCover 𝔥 ΦI).val.1 : G) ∧
      b.val.2 = (e b : R.rhoCover 𝔥 ΦI).val.2)
    {ι : Type w} (s : Finset ι) (n : ι → NM) (c : ℂ)
    (hExpansion : ∀ b ∈ P.zeroLevi.rhoCoverRegularSet 𝔟 Ψ,
      P.zeroLevi.weylDenominator 𝔟 Ψ b * Θδ (b.val.1 : P.zeroLevi.zeroGroup) =
        c * ∑ i ∈ s, P.zeroLevi.imaginarySignature 𝔟 Ψ
          ((Ψ).image (P.zeroLevi.normalizerTransport hM h𝔟 (n i))) *
          (ψ (e (rhoCoverWeylHom hM h𝔟
            (P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ) (n i) b)) : ℂ))
    (x : R.rhoCover 𝔥 ΦI) (hx : R.IsRegular (x.val.1 : G)) :
    let a := P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI ∘ n
    R.weylDenominator 𝔥 ΦI x * P.inducingCharacterTermOnCartan hSplit Θδ ν x.val.1 =
      (‖R.weylDenominator 𝔥 ΦI x‖ : ℂ) *
        (c * ∑ i ∈ s, R.imaginarySignature 𝔥 ΦI ((ΦI).image (R.normalizerTransport hI h𝔥 (a i))) *
          (ψ (imaginaryRhoCoverWeylHom hI h𝔥 (a i) hΦ x) : ℂ)) := by
  intro a
  obtain ⟨y, Y, hY, hxy⟩ := exists_mul_rhoCoverExp_cartanCompactPart hR h𝔥 hRoots x
  let t := rhoCoverExpOfRoots hR h𝔥 hRoots Y
  let b := e.symm y
  have hy : e b = y := e.apply_symm_apply y
  have hb₁ : (b.val.1 : G) = (y.val.val.1 : G) := hy ▸ (he b).1
  have hb₂ : b.val.2 = y.val.val.2 := hy ▸ (he b).2
  have hbReg : b ∈ P.zeroLevi.rhoCoverRegularSet 𝔟 Ψ :=
    P.mem_zeroLeviCoverRegularSet_of_mul_split hLie hR h𝔥 hSplit b y x hb₁ Y hY hxy
      (fun α hα => cartanRootCharacter_ne_one_of_regular hR h𝔥 (hRoots α hα) x.val.1 hx)
  have hDen : R.weylDenominator 𝔥 ΦI x = R.weylDenominator 𝔥 ΦI y := by
    rw [hxy]
    exact weylDenominator_mul_rhoCoverExp_eq_of_imaginary (Φ := ΦI) hR h𝔥
      (fun _ hα => (Finset.mem_filter.mp hα).2) y Y hY
  have hDenM := P.zeroLeviWeylDenominator_eq hLie h𝔥 hSplit Φ b y hb₁ hb₂
  have hT : P.inducingCharacterTermOnCartan hSplit Θδ ν x.val.1 =
      (‖R.weylDenominator 𝔥 ΦI y‖ : ℂ) * Θδ (b.val.1 : P.zeroLevi.zeroGroup) * (ψ t : ℂ) :=
    P.inducingCharacterTerm_eq_of_cover_decomposition hLie hR h𝔥 hSplit hΦ Θδ ν
      hDiff hν e he y Y hY _ (congrArg (fun z : R.rhoCover 𝔥 ΦI => (z.val.1 : G)) hxy)
  have hW (i : ι) :
      imaginaryRhoCoverWeylHom hI h𝔥 (a i) hΦ x =
        (e (rhoCoverWeylHom hM h𝔟
          (P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ) (n i) b) :
            R.rhoCover 𝔥 ΦI) * t := by
    change imaginaryRhoCoverWeylHom hI h𝔥
      (P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI (n i)) hΦ x = _
    rw [hxy, map_mul, ← hy,
      P.imaginaryRhoCoverWeylHom_zeroLeviCartanRhoCover hLie h𝔥 hSplit hM hI hΦ e he,
      P.imaginaryRhoCoverWeylHom_rhoCoverExp_split hLie h𝔥 hSplit hM hI hR hΦ _ Y hY]
  rw [hT, hDen]
  calc
    _ = (‖R.weylDenominator 𝔥 ΦI y‖ : ℂ) *
        ((P.zeroLevi.weylDenominator 𝔟 Ψ b * Θδ (b.val.1 : P.zeroLevi.zeroGroup)) *
          (ψ t : ℂ)) := by rw [hDenM]; ring
    _ = _ := by
      rw [hExpansion b hbReg, mul_assoc c, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [P.zeroLeviImaginarySignature_eq hLie h𝔥 hSplit hM hI hΦ, hW, map_mul, Units.val_mul,
        mul_assoc]
      rfl

end Langlands.RealReductive.ParabolicPair
