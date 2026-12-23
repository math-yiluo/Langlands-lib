import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrences
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter

/-! # A single general linear scalar in the even orthogonal matrix model -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits GLBlocks
open EvenOrthogonal (Cuts Index)
open EvenOrthogonal.MatrixModel (coord)
open scoped Langlands.PadicField.CanonicalLocalField

universe u q

/-- The raw block and wing actions of a scalar minus one are the interval
diagonals. After splitting, the same diagonal is obtained with either sign
on each nonzero coordinate of the cocharacter. -/
def EvenIntervalScalarStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
  (∀ (c : Cuts m) (k : c.ends)
    (g : GeneralLinear (SplitBC.size .sp (m+1)) F.Carrier),
    (∀ i j : Index m, g.val (coord m i) (coord m j) =
      c.blockAction (Pi.mulSingle k (GeneralLinear.scalar (-1)))
        (1 : EvenOrthogonal.full (m - c.last) d) (Pi.single j 1) i) →
    g.val = torus .even F.Carrier (∑ j, axis (slot c.widen k j)) (-1)) ∧
  (∀ (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val}) (k : c.finish.ends)
    (g : GeneralLinear (SplitBC.size .sp (m+1)) F.Carrier),
    (∀ i j : Index m, g.val (coord m i) (coord m j) =
      c.wingAction w (Pi.mulSingle k (GeneralLinear.scalar (-1))) (Pi.single j 1) i) →
    g.val = torus .even F.Carrier (∑ j, axis (slot c.finish k j)) (-1)) ∧
  ∀ {K : Type q} [Field K] [CharZero K] [Algebra F.Carrier K] (ρ : K)
    (hρ : ρ ^ 2 = algebraMap F.Carrier K d.val)
    (g : GeneralLinear (SplitBC.size .sp (m+1)) F.Carrier)
    (x y : ClassicalTits.Lattice (m+1)), g.val = torus .even F.Carrier x (-1) →
    (∀ i, y i = x i ∨ y i = -x i) →
    ((Even.splitting m d ρ hρ)⁻¹ : GeneralLinear _ K).val *
      (g.val.map (algebraMap F.Carrier K)) * (Even.splitting m d ρ hρ).val =
      torus .even K y (Units.map (algebraMap F.Carrier K).toMonoidHom (-1))

end Langlands.Endoscopy.GenericIntertwining
