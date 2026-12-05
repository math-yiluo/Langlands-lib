import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Langlands.Representation.Smooth.Definitions

/-! # Irreducible constituents of the restriction from the similitude group to the unitary group

Let `D` be a central simple unitary datum over the CM extension `K / E`, `G` its similitude group
and `G₀ = D.rationalUnitaryGroupScheme` its unitary group, the kernel of the multiplier. At a
finite place `p` of `ℚ`, `D.unitaryLocalInclusion p : G₀(ℚ_p) → G(ℚ_p)` includes the local points
of `G₀` in those of `G`. This file states `SimilitudeRestrictionConstituentStatement`: if an
irreducible admissible complex representation `π` of `G(ℚ_p)` has a nonzero
`G₀(ℚ_p)`-equivariant map to a representation `σ` of `G₀(ℚ_p)`, then some irreducible admissible
subquotient of the restriction of `π` to `G₀(ℚ_p)` embeds into `σ`.

This is the local restriction step in Clozel's comparison of a representation of the similitude
group with the representation of the unitary group that its restriction contains
(*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2, Lemme 5.6 and the compatibility with restriction
stated after (5.17), printed pp. 137–138). The file states the result and does not prove it.
See `SimilitudeRestrictionConstituentStatement.md`.
-/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- **Irreducible constituents of the restriction to the unitary group.** For every finite
place `p` of `ℚ`, every irreducible admissible complex representation `π` of the local points
`G(ℚ_p)` of the similitude group on a space `V`, and every complex representation `σ` of the local
points `G₀(ℚ_p)` of the unitary group on a space `Y`: if there is a nonzero
`G₀(ℚ_p)`-equivariant linear map from `π`, restricted along `D.unitaryLocalInclusion p`, to `σ`,
then there is an irreducible admissible representation `τ` of `G₀(ℚ_p)` on a complex space `Z`
with an injective equivariant map `τ → σ` which is a subquotient of the restriction of `π`
(`KottwitzUnramified.IsSubquotientOf`). -/
def SimilitudeRestrictionConstituentStatement : Prop :=
  ∀ (p : Langlands.Global.FinitePlace ℚ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (KottwitzUnramified.LocalPoints D.toSecondKindInvolution p) V)
    (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Y),
    π.IsIrreducible → Langlands.IsAdmissible π →
    (∃ f : Representation.IntertwiningMap (π.comp (D.unitaryLocalInclusion p) :
        Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) V) σ,
      f ≠ 0) →
    ∃ (Z : ModuleCat.{0} ℂ)
      (τ : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Z),
      τ.IsIrreducible ∧ Langlands.IsAdmissible τ ∧
      (∃ g : τ.IntertwiningMap σ, Function.Injective g) ∧
      KottwitzUnramified.IsSubquotientOf (π.comp (D.unitaryLocalInclusion p)) τ

end Langlands.Shimura.CentralSimpleUnitaryData
