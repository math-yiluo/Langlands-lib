import Langlands.Representation.RealReductive.FullSliceCharacterConjugation
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.OrbitalIntegral

/-!
# The inducing character term is a class function on `MA`

This module proves `InducingCharacterTermInvarianceStatement`: for a parabolic pair `P = MAN`
of a real reductive group, the term `|D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}` (`z = m exp H`) of
`ParabolicPair.inducingCharacterTerm` is invariant under conjugation by `MA`.

Each factor is handled separately. The Weyl discriminant of `MA` is invariant under
conjugation (`RealReductiveGroup.weylDiscriminant_mul_mul_inv`), and the `𝔞`-coordinate
`H = P.splitCoord z` is a homomorphism to the abelian group `𝔞`, hence also invariant. If
`D_{MA}(z) = 0` both sides vanish. Otherwise `z` is regular in `MA`, so its `M`-component
`m = P.zeroLeviPart z` is regular in `M` (`ParabolicPair.leviGroup_isRegular_iff`); the
`M`-component of `y z y⁻¹` is the conjugate of `m` by the `M`-component of `y`, because
`P.zeroLeviPart` is a homomorphism. Since `⁰M = M` (`ParabolicPair.zeroLevi_zeroGroup_eq_top`)
and the split Lie component of `M` is `0` (`ParabolicPair.zeroLevi_lieSplitComponent_eq_bot`),
the regular character function `Θ_δ` is invariant under conjugation at regular points
(`RealReductiveGroup.fullSliceCharacter_mul_mul_inv`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The `𝔞`-coordinate is invariant under conjugation in `MA`. -/
theorem splitCoord_mul_mul_inv (y x : P.leviSubgroup) :
    P.splitCoord (y * x * y⁻¹) = P.splitCoord x := by
  have h1 : P.splitCoord y + P.splitCoord y⁻¹ = 0 := by
    rw [← P.splitCoord_mul, mul_inv_cancel]
    exact P.splitCoord_of_mem P.zeroLeviSubgroup.one_mem
  rw [P.splitCoord_mul, P.splitCoord_mul]
  calc _ = P.splitCoord x + (P.splitCoord y + P.splitCoord y⁻¹) := by abel
    _ = _ := by rw [h1, add_zero]

end ParabolicPair

/-- **The inducing character term is a class function on `MA`.** -/
theorem inducingCharacterTermInvariance (R : RealReductiveGroup 𝔸 G) :
    InducingCharacterTermInvarianceStatement.{u, v, w} R := by
  intro _ P δ μM _ χM Θδ hΘ ν x y
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  have : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  have h₀ := P.zeroLevi_zeroGroup_eq_top
  have hmem : ∀ m : P.zeroLeviSubgroup, m ∈ P.zeroLevi.zeroGroup :=
    fun m => h₀ ▸ Subgroup.mem_top m
  have hD : P.leviGroup.weylDiscriminant (y * x * y⁻¹) = P.leviGroup.weylDiscriminant x :=
    P.leviGroup.weylDiscriminant_mul_mul_inv y x
  have hE : Complex.exp (ν (P.splitCoord (y * x * y⁻¹))) = Complex.exp (ν (P.splitCoord x)) := by
    rw [P.splitCoord_mul_mul_inv]
  unfold ParabolicPair.inducingCharacterTerm
  rw [dite_eq_left (hmem _), dite_eq_left (hmem _), hE, hD]
  by_cases hx : P.leviGroup.IsRegular x
  · congr 2
    have hreg : P.zeroLevi.IsRegular (P.zeroLeviPart x) := (P.leviGroup_isRegular_iff x).mp hx
    have key := P.zeroLevi.fullSliceCharacter_mul_mul_inv h₀ P.zeroLevi_lieSplitComponent_eq_bot
      hΘ (P.zeroLeviPart y) (P.zeroLeviPart x) hreg
    rw [← map_inv, ← map_mul, ← map_mul] at key
    exact key
  · have hx0 : P.leviGroup.weylDiscriminant x = 0 := not_not.mp hx
    simp [hx0]

end Langlands.RealReductive
