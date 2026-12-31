import Langlands.Representation.CuspidalInduction.Statement
import Langlands.Representation.Compact.FieldIsotypic
/-! Isotypicity of the first projectors. The isotypic component is defined
by all copies of a fixed irreducible representation, in arbitrary universes. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {W : Type w} [AddCommGroup W] [Module κ W]

def copies (π : Representation κ G V) {H : Subgroup G} (σ : Representation κ H W) :
    Submodule κ V := ⨆ f : σ.IntertwiningMap (π.comp H.subtype), LinearMap.range f.toLinearMap

theorem copies_eq_isotypic {H : Subgroup G} (σ : Representation κ H W) :
    copies π σ = (Langlands.Compact.SmoothMaschke.isotypic σ (π.comp H.subtype)).toSubmodule :=
  (Langlands.Compact.SmoothMaschke.toSubmodule_isotypic _ _).symm

end CuspidalInduction
