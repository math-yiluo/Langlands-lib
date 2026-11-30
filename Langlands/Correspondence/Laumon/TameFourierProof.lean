import Langlands.Correspondence.Laumon.ArithmeticKummerClean
import Langlands.Correspondence.Laumon.ArithmeticKummerFourierFormula
import Langlands.Correspondence.Laumon.ArithmeticFourierOrigin
import Langlands.Correspondence.Laumon.ArithmeticFourierConstantFormula
import Langlands.Correspondence.Laumon.ArithmeticGaussRank

/-!
# Proof of the statement on Kummer lines, the Gauss line and their Fourier transforms

This file proves `Langlands.Henniart.Laumon.KummerGaussFourierStatement` by assembling its seven
clauses from the modules that prove them.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Kummer lines, the Gauss line and their Fourier transform.** For a finite field `k`, a
prime `ℓ` different from its characteristic, `n > 0` with a primitive `n`-th root of unity in
`k` and a nontrivial additive character `ψ`: for a nontrivial character `χ` of `ℤ/n`, the Kummer
lines of `χ` and `χ⁻¹` are bounded constructible, the Kummer line of `χ` is clean at the origin,
the Gauss line is geometrically the regular module in degree zero, and the Fourier transform of
the extension by zero of the Kummer line is the extension by zero of the Kummer line of `χ⁻¹`
tensored with the Gauss line; moreover the punctual and the constant formulas hold. -/
theorem kummerGaussFourier : KummerGaussFourierStatement.{u} := by
  intro k _ _ ℓ _ _ n _ ζ₀ hζ₀ χ ψ hψ
  refine ⟨fun hχ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (boundedConstructibleKummerLine k ℓ n hζ₀ χ).property
  · exact (boundedConstructibleKummerLine k ℓ n hζ₀ χ⁻¹).property
  · exact ⟨arithmeticKummerCleanIso k ℓ n hζ₀ χ hχ⟩
  · exact nonempty_gaussLine_geometric_iso k ℓ n hζ₀ χ ψ hψ hχ
  · exact ⟨arithmeticKummerFourierIso k ℓ n hζ₀ χ ψ hχ⟩
  · exact arithmeticFourier_punctual k ℓ ψ
  · exact arithmeticFourier_constant k ℓ ψ hψ

end Langlands.Henniart.Laumon
