import Langlands.Correspondence.Laumon.ArithmeticFourierTwistedCompact
import Langlands.Correspondence.Laumon.ArithmeticKummerFourierFormula

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "j" => fourierPuncturedInclusion k
local notation "p" => fourierLineStructure k
local notation "s" => puncturedLineStructure k
local notation "r" => fourierNegativeOnePoint k

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "K₀" => boundedConstructibleKummerLine k ℓ n hζ₀
local notation "G₀" => boundedConstructibleGaussLine k ℓ n hζ₀

/-- Compact pushforward along the structure morphism of the affine line of the shifted
extension by zero of the Gauss integrand `K_χ ⊗ Lψ` is the Gauss line `G(χ, ψ)`: compact
pushforwards compose, the shift commutes with them, and the compact pushforward along the
structure morphism of the punctured line does not depend on the compactification. Both
characters may be trivial. -/
def gaussLineLowerShriekIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructibleLowerShriek ℓ p).obj ((shiftFunctor _ (1 : ℤ)).obj
      ((boundedConstructibleLowerShriek ℓ j).obj
        (boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ ψ))) ≅ G₀ χ ψ := by
  let I := boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ ψ
  let J := boundedConstructibleLowerShriek ℓ j
  let P := boundedConstructibleLowerShriek ℓ p
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have hjp : j ≫ p = s := Over.OverMorphism.ext rfl
  exact (P.commShiftIso (1 : ℤ)).app (J.obj I) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
    ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ j p).symm.app I ≪≫
      eqToIso (congrArg (fun g ↦ (boundedConstructibleLowerShriek ℓ g).obj I) hjp) ≪≫
      (boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
        (compactificationOverField s) (puncturedLineCompactification k)).app I)

set_option maxHeartbeats 800000 in
/-- The twisted compact cohomology `Rp_!(- ⊗ Lψ)[1]` of
`j_! K_{χ⁻¹}[1] ⊗ p^* G(χ, ψ)` is the shifted product `(G(χ⁻¹, ψ) ⊗ G(χ, ψ))[1]` of two Gauss
lines, by the projection formulas for `j` and for `p`. Both characters may be trivial. -/
def twistedCompactKummerGaussIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (arithmeticFourierTwistedCompactCohomology k ℓ ψ).obj
      ((shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ⁻¹)) ⊗
        (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p).obj (G₀ χ ψ)) ≅
      (shiftFunctor _ (1 : ℤ)).obj (G₀ χ⁻¹ ψ ⊗ G₀ χ ψ) := by
  let J := boundedConstructibleLowerShriek ℓ j
  let P := boundedConstructibleLowerShriek ℓ p
  let T := boundedConstructibleUpperStar 𝐐[ℓ] ℓ p
  let SA := shiftFunctor (Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧) (1 : ℤ)
  let K' := K₀ χ⁻¹
  let G := G₀ χ ψ
  let I' := boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ⁻¹ ψ
  let L := arithmeticFourierLineTwist k ℓ ψ
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let : (tensorRight L.obj).CommShift ℤ := DerivedCategory.commShiftTensorRight _ L.obj
  let e_j := @asIso _ _ _ _ _ (isIso_boundedConstructibleExceptionalProjectionMorphism ℓ j K' L)
  let e_p := @asIso _ _ _ _ _
    (isIso_boundedConstructibleExceptionalProjectionMorphism ℓ p (SA.obj (J.obj I')) G)
  have e₁ : SA.obj (J.obj K') ⊗ L ≅ SA.obj (J.obj I') :=
    ((tensorRight L).commShiftIso (1 : ℤ)).app (J.obj K') ≪≫ SA.mapIso e_j
  have e₂ : (SA.obj (J.obj K') ⊗ T.obj G) ⊗ L ≅ SA.obj (J.obj I') ⊗ T.obj G :=
    (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫ (e₁ ⊗ᵢ Iso.refl _)
  exact (shiftFunctor _ (1 : ℤ)).mapIso (P.mapIso e₂ ≪≫ e_p.symm ≪≫
    (gaussLineLowerShriekIso k ℓ n hζ₀ χ⁻¹ ψ ⊗ᵢ Iso.refl G))

set_option maxHeartbeats 800000 in
/-- For a nontrivial character `χ` of `ℤ/n` and a nontrivial additive character `ψ` of the
finite field `k`, the product `G(χ⁻¹, ψ) ⊗ G(χ, ψ)` of Gauss lines is the restriction of the
extension by zero `j_! K_χ` of the Kummer line to the rational point `-1`, Tate twisted by
`-1`. It is obtained by applying the twisted compact cohomology `Rp_!(- ⊗ Lψ)[1]` to the
Fourier transform formula `boundedConstructibleKummerFourierIso` and evaluating the left side
by `arithmeticFourierTwistedCompactIso`. -/
def boundedConstructibleGaussProductIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    G₀ χ⁻¹ ψ ⊗ G₀ χ ψ ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ r).obj
          ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ)) ⊗
        boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0 := by
  let J := boundedConstructibleLowerShriek ℓ j
  let R := boundedConstructibleUpperStar 𝐐[ℓ] ℓ r
  let S := shiftFunctor (Dᵇc((fourierBase k).left)⟦𝐐[ℓ]⟧) (1 : ℤ)
  let SA := shiftFunctor (Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧) (1 : ℤ)
  let K := K₀ χ
  let E₀ := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0
  let H := arithmeticFourierTwistedCompactCohomology k ℓ ψ
  let : (tensorRight E₀.obj).CommShift ℤ := DerivedCategory.commShiftTensorRight _ E₀.obj
  have e : S.obj (G₀ χ⁻¹ ψ ⊗ G₀ χ ψ) ≅ S.obj (R.obj (J.obj K) ⊗ E₀) :=
    (twistedCompactKummerGaussIso k ℓ n hζ₀ χ ψ).symm ≪≫
      H.mapIso (boundedConstructibleKummerFourierIso k ℓ n hζ₀ χ ψ hχ).symm ≪≫
      arithmeticFourierTwistedCompactIso k ℓ ψ hψ (SA.obj (J.obj K)) ≪≫
      ((R.commShiftIso (1 : ℤ)).app (J.obj K) ⊗ᵢ Iso.refl E₀) ≪≫
      ((tensorRight E₀).commShiftIso (1 : ℤ)).app (R.obj (J.obj K))
  exact (Functor.FullyFaithful.ofFullyFaithful S).preimageIso e

end Langlands.Henniart.Laumon
