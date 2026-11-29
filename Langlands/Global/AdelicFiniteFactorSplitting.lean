import Langlands.Global.AdelicFiniteFactors

/-! # Direct product splitting at a finite family of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

universe u v

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  {I : Type v} [Finite I] (j : I ↪ Place F)

local notation "A" => AdelicGroupPoints F G
local notation "C" => finiteFactorComplement F G j

private theorem commute_insertFiniteFactors (x : ∀ a, PlaceGroupPoints F G (j a)) (y : C) :
    Commute (insertFiniteFactors F G j x) (y : A) := by
  apply ext_atPlace F G
  intro i
  simp only [map_mul]
  by_cases hi : i ∈ Set.range j
  · obtain ⟨a, rfl⟩ := hi
    rw [(mem_finiteFactorComplement F G j y).mp y.property a, mul_one, one_mul]
  · rw [atPlace_insertFiniteFactors_of_notMem F G j _ hi, one_mul, mul_one]

/-- Inserting the selected local components and multiplying by an element of their
complement gives a direct product decomposition of the adelic point group. -/
def finiteFactorSplitting : (∀ a, PlaceGroupPoints F G (j a)) × C ≃ₜ* A where
  toFun p := insertFiniteFactors F G j p.1 * p.2
  invFun g := (projectFiniteFactors F G j g, dropFiniteFactors F G j g)
  left_inv p := by
    have hproj : projectFiniteFactors F G j (insertFiniteFactors F G j p.1 * p.2) = p.1 := by
      funext a
      change atPlace F G (j a) (insertFiniteFactors F G j p.1 * p.2) = p.1 a
      rw [map_mul, atPlace_insertFiniteFactors,
        (mem_finiteFactorComplement F G j p.2).mp p.2.property a, mul_one]
    refine Prod.ext hproj (Subtype.ext ?_)
    change (insertFiniteFactors F G j p.1 * p.2) *
      (insertFiniteFactors F G j
        (projectFiniteFactors F G j (insertFiniteFactors F G j p.1 * p.2)))⁻¹ = p.2
    rw [hproj, (commute_insertFiniteFactors F G j p.1 p.2).eq, mul_inv_cancel_right]
  right_inv g := by
    change insertFiniteFactors F G j (projectFiniteFactors F G j g) *
      (dropFiniteFactors F G j g : A) = g
    rw [(commute_insertFiniteFactors F G j _ _).eq, dropFiniteFactors_mul_insertFiniteFactors]
  map_mul' p q := by
    change insertFiniteFactors F G j (p.1 * q.1) * ((p.2 : A) * q.2) =
      (insertFiniteFactors F G j p.1 * p.2) * (insertFiniteFactors F G j q.1 * q.2)
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc (p.2 : A),
      ← (commute_insertFiniteFactors F G j q.1 p.2).eq, mul_assoc]
  continuous_toFun := ((insertFiniteFactors F G j).continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (projectFiniteFactors F G j).continuous.prodMk
    (dropFiniteFactors F G j).continuous

@[simp] theorem finiteFactorSplitting_apply (p : (∀ a, PlaceGroupPoints F G (j a)) × C) :
    finiteFactorSplitting F G j p = insertFiniteFactors F G j p.1 * p.2 := rfl

@[simp] theorem finiteFactorSplitting_symm_apply (g : A) :
    (finiteFactorSplitting F G j).symm g =
      (projectFiniteFactors F G j g, dropFiniteFactors F G j g) := rfl

end Langlands.Global.AdelicGroupPoints
