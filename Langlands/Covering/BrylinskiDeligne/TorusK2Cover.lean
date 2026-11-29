import Langlands.Covering.BrylinskiDeligne.QuadraticForm
import Langlands.GroupScheme.Torus.TensorSymbol
import Langlands.KTheory.MilnorK2
import Mathlib.GroupTheory.GroupExtension.Defs

/-! # The bisector cover of split torus points by symbolic Milnor K₂

For a split torus `T` over a field `F` and a bisector `D` of an integral quadratic form on the
actual cocharacter lattice of `T`, this module specializes the tensor symbol cocycle of
`Langlands.GroupScheme.TorusSymbol` to `D` and the canonical Steinberg symbol with values in
`MilnorK2 F`. It packages the resulting central extension of `T(F)` by `K₂(F)` as a Mathlib
`GroupExtension` with its distinguished section, following Brylinski–Deligne (3.9.3) and
Gan–Gao §2.6.

The cocycle is taken for the trivial action `TorusSymbol.coefficientAction` of `T(F)` on
`K₂(F)`. That action is part of the type of `TorusK2Cover.cocycle`, so the group structure of
`TorusK2Cover.Extension` is found by instance search without activating it.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.NormalizedTwoCocycle

universe u v

namespace Langlands.KTheory.SteinbergSymbol

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]

/-- A Steinberg symbol written as a curried multiplicative pairing. -/
def toPairing (s : SteinbergSymbol F A) : Fˣ →* Fˣ →* A :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (s a) (s.map_mul_right a)) fun a b =>
    MonoidHom.ext fun c => s.map_mul_left a b c

@[simp] theorem toPairing_apply (s : SteinbergSymbol F A) (a b : Fˣ) :
    s.toPairing a b = s a b :=
  rfl

end Langlands.KTheory.SteinbergSymbol

namespace Langlands.Covering.BrylinskiDeligne.TorusK2Cover

open KTheory

attribute [local instance] TorusSymbol.coefficientAction

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {Q : QuadraticForm ℤ (cocharacterLattice T)}
    (hT : IsSplitTorus T.toGrp) (D : Bisector Q)

local notation "Points" => rationalPoints T.toGrp

/-- The normalized cocycle on the actual rational points defined by the bilinear form of the
bisector and the canonical Milnor symbol. -/
def cocycle : NormalizedTwoCocycle Points (MilnorK2 F) :=
  TorusSymbol.normalizedCocycle hT D.form (MilnorK2.symbol F).toPairing

theorem cocycle_apply (x z : Points) :
    cocycle hT D (x, z) = TorusSymbol.symbol hT D.form (MilnorK2.symbol F).toPairing x z :=
  rfl

/-- On evaluated cocharacters the cocycle is the Milnor symbol raised to the bisector value:
`c_D(y(a), z(b)) = {a, b} ^ D(y, z)`. -/
@[simp] theorem cocycle_cocharacterPoint (y z : cocharacterLattice T) (a b : Fˣ) :
    cocycle hT D (TorusSymbol.cocharacterPoint y a, TorusSymbol.cocharacterPoint z b) =
      MilnorK2.symbol F a b ^ D.form y z :=
  TorusSymbol.symbol_cocharacterPoint hT D.form (MilnorK2.symbol F).toPairing y z a b

theorem cocycle_mul_left (x x' z : Points) :
    cocycle hT D (x * x', z) = cocycle hT D (x, z) * cocycle hT D (x', z) :=
  TorusSymbol.symbol_mul_left hT D.form _ x x' z

theorem cocycle_mul_right (x z z' : Points) :
    cocycle hT D (x, z * z') = cocycle hT D (x, z) * cocycle hT D (x, z') :=
  TorusSymbol.symbol_mul_right hT D.form _ x z z'

/-- The actual central extension group of the rational torus points. -/
abbrev Extension := (cocycle hT D).Extension

/-- The short exact sequence `K₂(F) → Extension → T(F)` of the bisector cover. -/
def groupExtension : GroupExtension (MilnorK2 F) (Extension hT D) Points where
  inl := TorusSymbol.inclusion hT D.form (MilnorK2.symbol F).toPairing
  rightHom := TorusSymbol.projection hT D.form (MilnorK2.symbol F).toPairing
  inl_injective := TorusSymbol.inclusion_injective hT D.form _
  rightHom_surjective := TorusSymbol.projection_surjective hT D.form _
  range_inl_eq_ker_rightHom := TorusSymbol.range_inclusion_eq_ker_projection hT D.form _

theorem groupExtension_inl :
    (groupExtension hT D).inl = Extension.inl (cocycle hT D) :=
  rfl

theorem groupExtension_rightHom :
    (groupExtension hT D).rightHom = Extension.projection (cocycle hT D) :=
  rfl

/-- The image of the coefficient group is central. -/
theorem central :
    (groupExtension hT D).inl.range ≤ Subgroup.center (Extension hT D) := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  exact (TorusSymbol.inclusion_central hT D.form _ a x).symm

/-- The distinguished section `x ↦ (1, x)` of the normalized cocycle extension. -/
def sectionMap : (groupExtension hT D).Section where
  toFun := Extension.sectionMap (cocycle hT D)
  rightInverse_rightHom := Extension.projection_sectionMap (cocycle hT D)

theorem sectionMap_apply (x : Points) :
    sectionMap hT D x = Extension.sectionMap (cocycle hT D) x :=
  rfl

@[simp] theorem rightHom_sectionMap (x : Points) :
    (groupExtension hT D).rightHom (sectionMap hT D x) = x :=
  rfl

@[simp] theorem sectionMap_one : sectionMap hT D 1 = 1 :=
  rfl

/-- The section product is the section at the point product, multiplied by the coefficient image
of the cocycle. -/
theorem sectionMap_mul (x z : Points) :
    sectionMap hT D x * sectionMap hT D z =
      (groupExtension hT D).inl (cocycle hT D (x, z)) * sectionMap hT D (x * z) :=
  Extension.sectionMap_mul (cocycle hT D) x z

/-- The section product on evaluated cocharacters:
`s(y(a)) s(z(b)) = i({a, b} ^ D(y, z)) s(y(a) z(b))`. -/
theorem sectionMap_cocharacterPoint_mul (y z : cocharacterLattice T) (a b : Fˣ) :
    sectionMap hT D (TorusSymbol.cocharacterPoint y a) *
        sectionMap hT D (TorusSymbol.cocharacterPoint z b) =
      (groupExtension hT D).inl (MilnorK2.symbol F a b ^ D.form y z) *
        sectionMap hT D (TorusSymbol.cocharacterPoint y a * TorusSymbol.cocharacterPoint z b) := by
  rw [sectionMap_mul, cocycle_cocharacterPoint]

/-- Every element of the extension is the coefficient image of its first coordinate times the
section at its projection. -/
theorem inl_mul_sectionMap (e : Extension hT D) :
    (groupExtension hT D).inl e.left * sectionMap hT D ((groupExtension hT D).rightHom e) = e :=
  Extension.inl_mul_sectionMap (cocycle hT D) e

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
