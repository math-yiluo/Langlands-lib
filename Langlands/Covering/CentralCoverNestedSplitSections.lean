import Langlands.Covering.CentralCoverSplitExponentDecomposition
import Langlands.Covering.CentralCoverIntertwiningTranslateSpan
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.AdelicSplitComponentShifts

/-! Compatibility of the logarithmic sections of nested positive split components. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "D[" J "]" => RealCharacterDual F (fam.P J)

/-- The mutually inverse base logarithm and split section together with a
continuous homomorphic lift of the section to the covering. -/
structure CoverPositiveSplitSection (π : E →* AdelicGroupPoints F G) (J : Idx) where
  base : Multiplicative D[J] →ₜ* AdelicGroupPoints F (fam.P J)
  lift : Multiplicative D[J] →* E
  mem : ∀ a, base a ∈ fam.positiveSplitComponent J
  log : ∀ a : Multiplicative D[J], characterLog F (fam.P J) (base a) = a.toAdd
  inv_log : ∀ a ∈ fam.positiveSplitComponent J, base (ofAdd (characterLog F (fam.P J) a)) = a
  continuous_lift : Continuous lift
  projects : ∀ a, π (lift a) = map F (fam.P J) G (fam.p J) (base a)

variable (hπ : IsFiniteCentralCovering π)

include hπ in
/-- Each standard positive split component admits the covering section. -/
theorem nonempty_coverPositiveSplitSection [IsTopologicalGroup E] (J : Idx) :
    Nonempty (CoverPositiveSplitSection fam π J) := by
  obtain ⟨s₀, s, hmem, hlog, hinv, hcont, hproj⟩ := exists_coverPositiveSplitSection hπ fam J
  exact ⟨⟨s₀, s, hmem, hlog, hinv, hcont, hproj⟩⟩

namespace CoverPositiveSplitSection

variable {fam}
variable {Q R : StandardIndex F G fam.i fam.ν}
  (sQ : CoverPositiveSplitSection fam π Q) (sR : CoverPositiveSplitSection fam π R) (hQR : Q ≤ R)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The positive split lift projects into the adelic positive split subgroup. -/
theorem lift_mem (s : CoverPositiveSplitSection fam π Q) (a : Multiplicative D[Q]) :
    s.lift a ∈ coverPositiveSplitSubgroup fam π Q := ⟨s.base a, s.mem a, (s.projects a).symm⟩

/-- The split section followed by its adelic embedding is injective. -/
theorem base_map_injective (s : CoverPositiveSplitSection fam π Q) :
    Function.Injective fun a : Multiplicative D[Q] => map F (fam.P Q) G (fam.p Q) (s.base a) := by
  intro a b hab
  have h := (AdelicGroupPoints.isClosedEmbedding_map F (fam.P Q) G (fam.p Q)).injective hab
  exact toAdd.injective ((s.log a).symm.trans
    ((congrArg (characterLog F (fam.P Q)) h).trans (s.log b)))

/-- The nested section argument before bundling its group law. -/
def nestedArgument (a : Multiplicative D[R]) : Multiplicative D[Q] :=
  ofAdd (characterLog F (fam.P Q) (fam.splitLift hQR ⟨sR.base a, sR.mem a⟩).val)

/-- The nested argument yields the specified positive point of the smaller parabolic. -/
theorem base_nestedArgument (a : Multiplicative D[R]) :
    sQ.base (sR.nestedArgument hQR a) = (fam.splitLift hQR ⟨sR.base a, sR.mem a⟩).val :=
  sQ.inv_log _ (fam.splitLift hQR ⟨sR.base a, sR.mem a⟩).property

/-- Both sections of a nested split point have the same adelic image. -/
theorem map_base_nestedArgument (a : Multiplicative D[R]) :
    map F (fam.P Q) G (fam.p Q) (sQ.base (sR.nestedArgument hQR a)) =
      map F (fam.P R) G (fam.p R) (sR.base a) := by
  rw [sQ.base_nestedArgument sR hQR a]
  exact fam.map_splitLift hQR ⟨sR.base a, sR.mem a⟩

/-- The map from the larger parabolic's split logarithms into the smaller
parabolic's split logarithms preserves the group law. -/
def nestedLog : Multiplicative D[R] →* Multiplicative D[Q] where
  toFun := sR.nestedArgument hQR
  map_one' := sQ.base_map_injective (by
    change map F (fam.P Q) G (fam.p Q) (sQ.base (sR.nestedArgument hQR 1)) =
      map F (fam.P Q) G (fam.p Q) (sQ.base 1)
    rw [sQ.map_base_nestedArgument sR hQR]
    simp only [map_one])
  map_mul' a b := sQ.base_map_injective (by
    change map F (fam.P Q) G (fam.p Q) (sQ.base (sR.nestedArgument hQR (a * b))) =
      map F (fam.P Q) G (fam.p Q) (sQ.base (sR.nestedArgument hQR a * sR.nestedArgument hQR b))
    rw [sQ.map_base_nestedArgument sR hQR, map_mul, map_mul, map_mul, map_mul,
      sQ.map_base_nestedArgument sR hQR, sQ.map_base_nestedArgument sR hQR])

include hπ in
/-- The covering lifts of a nested split point coincide. -/
theorem lift_nestedLog (a : Multiplicative D[R]) :
    sQ.lift (sQ.nestedLog sR hQR a) = sR.lift a := by
  let n := Nat.card π.ker
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hPow : Function.Surjective fun a : Multiplicative D[R] => a ^ n := by
    intro a
    refine ⟨ofAdd ((n : ℝ)⁻¹ • a.toAdd), toAdd.injective ?_⟩
    change n • ((n : ℝ)⁻¹ • a.toAdd) = a.toAdd
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  have he : π.comp (sQ.lift.comp (sQ.nestedLog sR hQR)) = π.comp sR.lift := by
    apply MonoidHom.ext
    intro x
    change π (sQ.lift (sR.nestedArgument hQR x)) = π (sR.lift x)
    rw [sQ.projects, sR.projects, sQ.map_base_nestedArgument sR hQR]
  exact DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hPow he) a

end CoverPositiveSplitSection

/-- Sections for two nested standard parabolics have compatible lifted shifts. -/
def CoverNestedSplitSectionsStatement {Q R : Idx} (hQR : Q ≤ R) : Prop :=
  have := hπ
  ∀ (sQ : CoverPositiveSplitSection fam π Q) (sR : CoverPositiveSplitSection fam π R),
    sQ.lift.comp (sQ.nestedLog sR hQR) = sR.lift

theorem coverNestedSplitSections {Q R : Idx} (hQR : Q ≤ R) :
    CoverNestedSplitSectionsStatement fam hπ hQR := by
  intro sQ sR
  exact MonoidHom.ext (sQ.lift_nestedLog hπ sR hQR)

end Langlands.Covering.CentralCover
