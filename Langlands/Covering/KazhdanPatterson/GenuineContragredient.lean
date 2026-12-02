import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Representation.Category.Contragredient

/-! # The contragredient with inverse coefficient character -/

namespace Langlands.KazhdanPatterson

universe uA uG uV

/-- Inverting the values of a faithful complex coefficient character
preserves faithfulness. -/
def FaithfulCoefficientCharacter.inverse {A : Type uA} [CommGroup A]
    (ε : FaithfulCoefficientCharacter A) : FaithfulCoefficientCharacter A :=
  ⟨ε.val⁻¹, inv_injective.comp ε.property⟩

namespace GenuineSmoothRep

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {ι : A →* G} {ε : FaithfulCoefficientCharacter A}

/-- Smooth linear functionals on a genuine representation, with the
contragredient action and inverse coefficient character. -/
noncomputable def contragredient (V : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    GenuineSmoothRep.{uA, uG, uV} ι ε.inverse :=
  ⟨V.obj.contragredient, by
    intro a ℓ
    change SmoothDual V.obj.representation at ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change (ℓ : Module.Dual ℂ V.obj) (V.obj.representation (ι a)⁻¹ v) =
      ((ε.val⁻¹ a : ℂˣ) : ℂ) • (ℓ : Module.Dual ℂ V.obj) v
    rw [← map_inv, V.property, map_smul, map_inv, MonoidHom.inv_apply]
  ⟩

end GenuineSmoothRep

end Langlands.KazhdanPatterson
