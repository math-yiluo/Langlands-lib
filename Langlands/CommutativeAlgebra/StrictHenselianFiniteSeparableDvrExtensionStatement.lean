import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Separable

/-! # Strict henselianity of a discrete valuation ring of a finite separable extension -/

universe u

open IsLocalRing

namespace Langlands.CommutativeAlgebra

/-- Let `W` be a strictly Henselian discrete valuation ring (`HenselianLocalRing W`, with
separably closed residue field) with fraction field `L`, let `L'` be a finite separable
extension of `L`, and let `W'` be a discrete valuation ring with fraction field `L'` and a
local homomorphism `W → W'` compatible with `W → L → L'`. Then `W'` is strictly Henselian:
it is a Henselian local ring and its residue field is separably closed. (The image of `W'` in
`L'` is the integral closure of `W` in `L'`: see Stacks Tag 09E8 for the finite normalization
over a Henselian discrete valuation ring and the paired Markdown for its identification with
`W'`; Stacks Tag 04GH gives Henselianity of a finite local algebra over a Henselian ring.) -/
def StrictHenselianFiniteSeparableDvrExtensionStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (L' : Type u) [Field L'] [Algebra L L'] [Module.Finite L L'] [Algebra.IsSeparable L L']
    (W' : Type u) [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
    [Algebra W W'] [IsLocalHom (algebraMap W W')] [Algebra W' L'] [IsFractionRing W' L']
    [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L'],
    HenselianLocalRing W' ∧ IsSepClosed (ResidueField W')

end Langlands.CommutativeAlgebra
