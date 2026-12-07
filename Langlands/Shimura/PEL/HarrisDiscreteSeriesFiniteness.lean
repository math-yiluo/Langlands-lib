import Langlands.Shimura.PEL.HarrisGKDeterminationProof
import Langlands.Shimura.PEL.HarrisGKFinitenessProof
import Langlands.Shimura.PEL.HarrisGKSubmoduleProof

/-!
# Finiteness of the Harris discrete-series packet

For an irreducible coefficient `ρ` of the unitary similitude group `G` attached
to `D`, a central character `χ` and a Haar measure on the norm-one group, the
discrete-series representations of `G(ℝ)` with central character `χ⁻¹` and the
infinitesimal character of the contragredient of `ρ` fall into finitely many
equivalence classes. For an acceptable connected semisimple group with a compact
Cartan subgroup, the classical background is Harish-Chandra's count of the
discrete-series classes with a given regular infinitesimal character
(*Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
Introduction and Theorem 15).

The theorem applies the reduction `harrisDiscreteSeriesFinitenessReduction` to
the Library's proofs of its three premises: finiteness of the irreducible admissible
`(𝔤, K∞)`-modules with a given central action (`harrisGKFiniteness`), the
existence of such a submodule of the `K∞`-finite vectors (`harrisGKSubmodule`),
and the determination of the representation by that submodule
(`harrisGKDetermination`).
-/

open Algebra

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The discrete-series representations of `G(ℝ)` with a prescribed central
character and the infinitesimal character of the contragredient coefficient
fall into finitely many equivalence classes. -/
theorem harrisDiscreteSeriesFiniteness [FiniteDimensional L W] :
    HarrisDiscreteSeriesFinitenessStatement.{u,v,w,a,h} D C ρ :=
  harrisDiscreteSeriesFinitenessReduction D C ρ (harrisGKFiniteness D C)
    (harrisGKSubmodule D C) (harrisGKDetermination D C)

end Langlands.Shimura.KottwitzReal
