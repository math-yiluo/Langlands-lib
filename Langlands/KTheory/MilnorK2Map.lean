import Langlands.KTheory.MilnorK2
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Change of field for symbolic Milnor K₂

A field homomorphism `f : F →+* G` maps units to units and preserves the equation `a + b = 1`.
Pulling a Steinberg symbol on `G` back along the induced map of unit groups therefore gives a
Steinberg symbol on `F`. Applied to the canonical symbol of `G`, the universal property of
`MilnorK2 F` (Milnor, *Introduction to Algebraic K-Theory*, Theorem 11.1 and Corollary 11.3)
gives the homomorphism `MilnorK2.map f : MilnorK2 F →* MilnorK2 G` with
`{a, b} ↦ {f a, f b}`.
-/

namespace Langlands.KTheory

universe u v w

variable {F : Type u} [Field F] {G : Type v} [Field G] {A : Type w} [CommGroup A]

namespace SteinbergSymbol

/-- The pullback of a Steinberg symbol `s` on `G` along a field homomorphism `f : F →+* G`:
the symbol on `F` sending units `a, b` to `s (f a) (f b)`, where `f` acts on units through
`Units.map`. -/
def comap (f : F →+* G) (s : SteinbergSymbol G A) : SteinbergSymbol F A where
  toFun a b := s (Units.map (f : F →* G) a) (Units.map (f : F →* G) b)
  map_mul_left' a₁ a₂ b := by rw [map_mul, s.map_mul_left]
  map_mul_right' a b₁ b₂ := by rw [map_mul, s.map_mul_right]
  steinberg' a b hab := s.steinberg _ _ (by
    rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, ← map_add, hab, map_one])

@[simp]
theorem comap_apply (f : F →+* G) (s : SteinbergSymbol G A) (a b : Fˣ) :
    s.comap f a b = s (Units.map (f : F →* G) a) (Units.map (f : F →* G) b) :=
  rfl

end SteinbergSymbol

namespace MilnorK2

/-- The homomorphism `MilnorK2 F →* MilnorK2 G` induced by a field homomorphism
`f : F →+* G`: the lift of the canonical symbol of `G` pulled back along `f`. -/
def map (f : F →+* G) : MilnorK2 F →* MilnorK2 G :=
  lift ((symbol G).comap f)

/-- The change-of-field homomorphism sends the symbol `{a, b}` to `{f a, f b}`. -/
@[simp]
theorem map_symbol (f : F →+* G) (a b : Fˣ) :
    map f (symbol F a b) = symbol G (Units.map (f : F →* G) a) (Units.map (f : F →* G) b) :=
  rfl

end MilnorK2

end Langlands.KTheory
