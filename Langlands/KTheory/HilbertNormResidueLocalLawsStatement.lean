import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.HilbertPowerQuotient

/-!
# Continuity and nondegeneracy of the arithmetic Hilbert symbol

`HilbertNormResidueLocalLawsStatement` asserts, for a nonarchimedean local field `F`
containing a primitive `n`-th root of unity, that the arithmetic Hilbert norm-residue
pairing `hilbertNormResiduePairing` is jointly continuous on `Fˣ × Fˣ` and that the pairing
it induces on `Fˣ/Fˣⁿ` (`pairingOnUnitPowerQuotient`) is nondegenerate in both arguments.

Sources: Milnor, *Introduction to Algebraic K-Theory* (1971), Remark 15.10, printed p. 152,
and §16, printed p. 156; Neukirch, *Algebraic Number Theory* (1999), Chapter V, (1.4),
(1.5) and §3, printed pp. 321–334. This file states the assertion and does not prove it.
-/

namespace Langlands.KTheory

universe u

/-- For a nonarchimedean local field `F` with a primitive `n`-th root of unity: the
arithmetic Hilbert pairing `s = hilbertNormResiduePairing hζ` is jointly continuous on
`Fˣ × Fˣ` (with the unit topology on `Fˣ` and the subspace topology of `Fˣ` on the target
`rootsOfUnity n F`), and the induced pairing `q` on `UnitsModPow F n = Fˣ/Fˣⁿ` has trivial
left and right kernels: `q` and `q.flip` are injective as homomorphisms into
`UnitsModPow F n →* rootsOfUnity n F`. Surjectivity onto that character group is not
asserted. -/
def HilbertNormResidueLocalLawsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty),
    let s := hilbertNormResiduePairing hζ
    let q := pairingOnUnitPowerQuotient n s
    Continuous (fun p : Fˣ × Fˣ ↦ s p.1 p.2) ∧
      Function.Injective q ∧ Function.Injective q.flip

end Langlands.KTheory
