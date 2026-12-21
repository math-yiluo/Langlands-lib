import Langlands.Stabilization.Local.WeilLocalization
import Langlands.ClassFieldTheory.Global.RelativeWeilTransfer

/-! # Splitting-field characters in idèle class coordinates -/

noncomputable section

namespace Langlands.Stabilization.Local.WeilAbelianization

open Langlands.Global ClassFieldTheory.Global WeilLocalization Topology

universe u v

attribute [local instance] FiniteGaloisLayer.galoisTopology

variable {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
  {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)

private theorem level_mem (x : (projection S E).ker) :
    S.toLevel E x.val ∈ RelativeWeilGroup.ideleClassSubgroup c F E := by
  rw [RelativeWeilGroup.ideleClassSubgroup, RelativeWeilGroup.exact]
  exact x.property

/-- Restriction of the level projection to the splitting kernel. -/
def toSubgroup : (projection S E).ker →ₜ* RelativeWeilGroup.ideleClassSubgroup c F E where
  toFun x := ⟨S.toLevel E x.val, level_mem S E x⟩
  map_one' := Subtype.ext (map_one (S.toLevel E))
  map_mul' x y := Subtype.ext (map_mul (S.toLevel E) x.val y.val)
  continuous_toFun := ((S.toLevel E).continuous.comp continuous_subtype_val).subtype_mk
    (level_mem S E)

/-- Projection to idèle classes via the inverse of the inclusion at level `E`. -/
def toClasses : (projection S E).ker →ₜ* IdeleClasses E where
  toMonoidHom := (RelativeWeilGroup.ideleClassSubgroupEquiv c F E).toMulEquiv.toMonoidHom.comp
    (toSubgroup S E).toMonoidHom
  continuous_toFun := (RelativeWeilGroup.ideleClassSubgroupEquiv c F E).continuous.comp
    (toSubgroup S E).continuous

theorem inclusion_toClasses (x : (projection S E).ker) :
    RelativeWeilGroup.inclusion c F E (toClasses S E x) = S.toLevel E x.val :=
  RelativeWeilGroup.inclusion_ideleClassSubgroupEquiv c F E (toSubgroup S E x)

/-- Each splitting-field character with values in a Hausdorff abelian group comes
from a unique continuous homomorphism on idèle classes. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω),
    IsOpenQuotientMap (S.toLevel E) ∧ IsOpenQuotientMap (toClasses S E) ∧
    (toClasses S E).toMonoidHom.ker = (commutator (projection S E).ker).topologicalClosure ∧
    ∀ {A : Type v} [CommGroup A] [TopologicalSpace A] [T2Space A]
      (χ : (projection S E).ker →ₜ* A),
      ∃! ψ : IdeleClasses E →ₜ* A, ψ.comp (toClasses S E) = χ

end Langlands.Stabilization.Local.WeilAbelianization
