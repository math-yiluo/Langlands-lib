import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelStatement
import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneTorusCocycle
import Langlands.Covering.BrylinskiDeligne.SL2SteinbergLift

/-! # The rank-one Steinberg kernel as the symplectic symbol group -/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KazhdanPatterson

universe u

local notation "D" => typeASteinbergData 1
local notation "α₀" => TypeARoot.simple (m := 1) 0

private theorem rankOne_roots :
    ∃ α : TypeARoot 2, (D).opposite α ≠ α ∧ ∀ β, β = α ∨ β = (D).opposite α := by
  refine ⟨α₀, ?_, TypeARankOne.root_eq_positive_or_opposite⟩
  decide

variable (F : Type*) [Field F]

local notation "p" => typeASteinbergProjection 1 F
local notation "q" => SteinbergGroup.toTorusDefectQuotient (F := F) D

private theorem ker_rankOne_projection : (q).ker = (p).ker := by
  rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective q _
    (typeARankOneSteinbergPresentation F).1]

namespace SymplecticSteinbergK2

private def toSL2Kernel : SymplecticSteinbergK2 F →* (p).ker :=
  (MulEquiv.subgroupCongr (ker_rankOne_projection F)).toMonoidHom.comp
    (SteinbergGroup.rankOneTorusKernelMap (F := F) D rfl rankOne_roots α₀)

private theorem toSL2Kernel_symbol (a b : Fˣ) :
    toSL2Kernel F (symbol a b) =
      ⟨SteinbergGroup.torusDefect D α₀ a b, typeASteinbergProjection_torusDefect α₀ a b⟩ :=
  Subtype.ext (SteinbergGroup.coe_rankOneTorusKernelMap_symbol D rfl rankOne_roots α₀ a b)

private theorem toSL2Kernel_surjective : Function.Surjective (toSL2Kernel F) :=
  (MulEquiv.subgroupCongr (ker_rankOne_projection F)).surjective.comp
    (SteinbergGroup.rankOneTorusKernelMap_surjective D rfl rankOne_roots α₀)

private theorem fromSL2Kernel_leftInverse :
    Function.LeftInverse (fromSL2Kernel F) (toSL2Kernel F) := by
  have h : (fromSL2Kernel F).comp (toSL2Kernel F) = MonoidHom.id _ := by
    apply hom_ext
    intro a b
    simp only [MonoidHom.comp_apply, toSL2Kernel_symbol, fromSL2Kernel_torusDefect,
      MonoidHom.id_apply]
  exact DFunLike.congr_fun h

/-- The symbol evaluation and the coefficient of the matrix lift are inverse
homomorphisms between the symplectic symbol group and the rank-one kernel. -/
noncomputable def sl2KernelEquiv : SymplecticSteinbergK2 F ≃* (p).ker where
  toFun := toSL2Kernel F
  invFun := fromSL2Kernel F
  left_inv := fromSL2Kernel_leftInverse F
  right_inv := (fromSL2Kernel_leftInverse F).rightInverse_of_surjective
    (toSL2Kernel_surjective F)
  map_mul' := map_mul (toSL2Kernel F)

@[simp] theorem coe_sl2KernelEquiv_symbol (a b : Fˣ) :
    (sl2KernelEquiv F (symbol a b) : TypeASteinbergGroup 1 F) =
      SteinbergGroup.torusDefect D α₀ a b :=
  congrArg Subtype.val (toSL2Kernel_symbol F a b)

end SymplecticSteinbergK2

/-- The rank-one kernel of the Steinberg projection is central and has the
symplectic symbol presentation with the specified simple-root defects. -/
theorem typeARankOneMatsumotoKernel : TypeARankOneMatsumotoKernelStatement.{u} := by
  intro F _
  refine ⟨?_, ⟨SymplecticSteinbergK2.sl2KernelEquiv F, ?_⟩⟩
  · rw [← ker_rankOne_projection F]
    exact steinbergRankOneCentrality F D rfl rankOne_roots
  · rintro _ ⟨i, rfl⟩ a b
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact SymplecticSteinbergK2.coe_sl2KernelEquiv_symbol F a b

end Langlands.Covering.BrylinskiDeligne
