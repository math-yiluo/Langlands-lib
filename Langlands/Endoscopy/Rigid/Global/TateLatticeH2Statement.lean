import Langlands.Endoscopy.Rigid.Global.TateCanonical

/-! # Relative degree-two Tate duality on lattices

The surjectivity in degree two of Kaletha, *Global rigid inner forms*,
§3.1, (3.1), allowing enlargement of the set of places.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois Multiplicative
open scoped Classical

universe u

/-- Over a fixed splitting field every degree-two class with torus coefficients
is represented by contracting the third Tate component with an equivariant
degree-zero divisor, after adjoining finitely many places. -/
def TateLatticeH2Statement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F), i.Admissible ι →
  ∀ (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [DistribMulAction i.level.Quot X]
    (a : i.level.Quot → i.level.Quot → (Multiplicative X →* i.fieldˣ)),
    a 1 1 = 1 →
    (∀ q r s x,
      Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv (a r s (ofAdd (q⁻¹ • x))) *
        a q (r * s) (ofAdd x) =
      a (q * r) s (ofAdd x) * a q r (ofAdd x)) →
    ∃ S, let j : Index F := ⟨i.level, S⟩
      i.places ⊆ S ∧ j.Admissible ι ∧
      ∀ c : j.TateCocycle ι, c.IsFundamental →
      ∃ (d : X →+ (j.PlacesAbove ι → ℤ))
        (t : i.level.Quot → (Multiplicative X →* i.fieldˣ)),
        (∀ x, ∑ w, d x w = 0) ∧
        (∀ (q : i.level.Quot) x w, d (q • x) (j.shift ι q w) = d x w) ∧
        ∀ q r x b, a q r (ofAdd x) * t (q * r) (ofAdd x) =
          t q (ofAdd x) *
            Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv (t r (ofAdd (q⁻¹ • x))) *
            ∏ w, ((c (q, r)).ratio w b : i.fieldˣ) ^ d x w

end Langlands.Endoscopy.Rigid.Global
