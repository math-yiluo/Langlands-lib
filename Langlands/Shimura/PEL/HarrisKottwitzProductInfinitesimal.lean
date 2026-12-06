import Langlands.Algebra.EnvelopingPiCenter
import Langlands.Shimura.PEL.HarrisKottwitzTracelessInfinitesimal
import Mathlib.Algebra.Algebra.Prod

/-! # Infinitesimal characters of the Harris Lie factors -/

noncomputable section

open Langlands.Algebra.LieEnvelopingEquiv
open LieAlgebra.SpecialLinear (sl)
open scoped LieAlgebra.Pi

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I V W : Type*} [LieRing A] [LieAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z(" A ")" => Subalgebra.center ℂ (U A)

/-- The centre elements that act as the same scalar in two actions form a subalgebra. -/
def commonInfinitesimalScalarSubalgebra (π : A →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π' : A →ₗ⁅ℂ⁆ Module.End ℂ W) : Subalgebra ℂ Z(A) :=
  (⊥ : Subalgebra ℂ (Module.End ℂ V × Module.End ℂ W)).comap
    (((UniversalEnvelopingAlgebra.lift ℂ π).prod
      (UniversalEnvelopingAlgebra.lift ℂ π')).comp Z(A).val)

theorem mem_commonInfinitesimalScalarSubalgebra (π : A →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π' : A →ₗ⁅ℂ⁆ Module.End ℂ W) (z : Z(A)) :
    z ∈ commonInfinitesimalScalarSubalgebra π π' ↔
      ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ π z = c • 1 ∧
        UniversalEnvelopingAlgebra.lift ℂ π' z = c • 1 := by
  change ((UniversalEnvelopingAlgebra.lift ℂ π z, UniversalEnvelopingAlgebra.lift ℂ π' z) :
    Module.End ℂ V × Module.End ℂ W) ∈ (⊥ : Subalgebra ℂ _) ↔ _
  rw [Algebra.mem_bot]
  constructor
  · rintro ⟨c, hc⟩
    change (algebraMap ℂ (Module.End ℂ V) c, algebraMap ℂ (Module.End ℂ W) c) = _ at hc
    refine ⟨c, ?_, ?_⟩
    · simpa only [Algebra.algebraMap_eq_smul_one] using
        (congrArg Prod.fst hc).symm
    · simpa only [Algebra.algebraMap_eq_smul_one] using
        (congrArg Prod.snd hc).symm
  · rintro ⟨c, hc, hc'⟩
    refine ⟨c, ?_⟩
    change (algebraMap ℂ (Module.End ℂ V) c, algebraMap ℂ (Module.End ℂ W) c) = _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hc, hc']

private theorem lift_comp_map [LieRing B] [LieAlgebra ℂ B]
    (π : B →ₗ⁅ℂ⁆ Module.End ℂ V) (f : A →ₗ⁅ℂ⁆ B) :
    (UniversalEnvelopingAlgebra.lift ℂ π).comp (map f) =
      UniversalEnvelopingAlgebra.lift ℂ (π.comp f) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ π (map f (UniversalEnvelopingAlgebra.ι ℂ X)) =
    UniversalEnvelopingAlgebra.lift ℂ (π.comp f) (UniversalEnvelopingAlgebra.ι ℂ X)
  simp only [map_generator, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]

/-- For a finite product, a common infinitesimal character is equivalent to common
infinitesimal characters on the coordinate Lie algebras. -/
theorem hasCommonInfinitesimalCharacter_iff_coordinate [Finite I] [DecidableEq I]
    (π : (I → A) →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : (I → A) →ₗ⁅ℂ⁆ Module.End ℂ W) :
    HasCommonInfinitesimalCharacter π π' ↔
      ∀ i : I, HasCommonInfinitesimalCharacter
        (π.comp (coordinateLieInclusion ℂ A i)) (π'.comp (coordinateLieInclusion ℂ A i)) := by
  let S := commonInfinitesimalScalarSubalgebra π π'
  have hi (i : I) (z : Z(A)) : coordinateCenterInclusion ℂ A i z ∈ S ↔
      ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ (π.comp (coordinateLieInclusion ℂ A i)) z =
        c • 1 ∧ UniversalEnvelopingAlgebra.lift ℂ (π'.comp (coordinateLieInclusion ℂ A i)) z =
        c • 1 := by
    simp only [S, mem_commonInfinitesimalScalarSubalgebra, coordinateCenterInclusion_val,
      ← AlgHom.comp_apply, lift_comp_map]
  constructor
  · intro h i z
    exact (hi i z).mp ((mem_commonInfinitesimalScalarSubalgebra π π' _).mpr
      (h (coordinateCenterInclusion ℂ A i z)))
  · intro h z
    have hS : S = ⊤ := eq_top_of_coordinateCenterInclusion ℂ A S
      fun i z' => (hi i z').mpr (h i z')
    apply (mem_commonInfinitesimalScalarSubalgebra π π' z).mp
    change z ∈ S
    simp [hS]

/-- A common infinitesimal character on the Harris matrix Lie algebra can be tested using
its place identities and the special linear Lie algebra at each place. -/
theorem hasCommonInfinitesimalCharacter_iff_harrisTracelessFactors {n : ℕ}
    [Fintype I] [DecidableEq I]
    (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π' : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W) :
    HasCommonInfinitesimalCharacter π π' ↔
      (∀ i, ∃ c : ℂ, π (harrisScalarLieDirection i) = c • 1 ∧
        π' (harrisScalarLieDirection i) = c • 1) ∧
      ∀ i : I, HasCommonInfinitesimalCharacter
        ((π.comp harrisTracelessLieInclusion).comp (coordinateLieInclusion ℂ (sl (Fin n) ℂ) i))
        ((π'.comp harrisTracelessLieInclusion).comp (coordinateLieInclusion ℂ (sl (Fin n) ℂ) i)) := by
  rw [hasCommonInfinitesimalCharacter_iff_harrisTraceless,
    hasCommonInfinitesimalCharacter_iff_coordinate]

end Langlands.Shimura.KottwitzReal
