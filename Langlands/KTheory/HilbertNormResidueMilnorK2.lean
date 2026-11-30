import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.HilbertNormResidueSteinbergProof
import Langlands.KTheory.MilnorK2

/-!
# The arithmetic Hilbert symbol as a Steinberg symbol and on Milnor K₂

For a nonarchimedean local field `F` containing a primitive `n`-th root of
unity, the arithmetic Hilbert norm-residue symbol `hilbertNormResidue hζ` is
bimultiplicative (`hilbertNormResiduePairing`) and trivial on pairs of units
summing to one (`hilbertNormResidue_steinberg`). It is therefore a Steinberg
symbol, `hilbertNormResidueSteinbergSymbol hζ`, with values in
`rootsOfUnity n F`. By the universal property of symbolic Milnor K₂ it induces
the homomorphism `MilnorK2.hilbertNormResidue hζ : MilnorK2 F →* rootsOfUnity n F`,
which sends the symbol `{a, b}` to `hilbertNormResidue hζ a b`
(`MilnorK2.hilbertNormResidue_symbol`).

Source: Milnor, *Introduction to Algebraic K-Theory* (1971), Corollary 11.3,
printed p. 94, and Remark 15.10, printed p. 152
(`milnor-1971-introduction-algebraic-k-theory`).
-/

noncomputable section

namespace Langlands.KTheory

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The arithmetic Hilbert norm-residue symbol as a Steinberg symbol with values in
`rootsOfUnity n F`: its underlying function is `hilbertNormResidue hζ`, its two
multiplicativity laws are those of `hilbertNormResiduePairing hζ`, and its Steinberg
relation is `hilbertNormResidue_steinberg`. -/
def hilbertNormResidueSteinbergSymbol (hζ : (primitiveRoots n F).Nonempty) :
    SteinbergSymbol F (rootsOfUnity n F) where
  toFun := hilbertNormResidue hζ
  map_mul_left' a₁ a₂ b := DFunLike.congr_fun ((hilbertNormResiduePairing hζ).map_mul a₁ a₂) b
  map_mul_right' a b₁ b₂ := (hilbertNormResiduePairing hζ a).map_mul b₁ b₂
  steinberg' := hilbertNormResidue_steinberg hζ

/-- The Steinberg symbol evaluates to the arithmetic Hilbert symbol. -/
@[simp]
theorem hilbertNormResidueSteinbergSymbol_apply (hζ : (primitiveRoots n F).Nonempty)
    (a b : Fˣ) : hilbertNormResidueSteinbergSymbol hζ a b = hilbertNormResidue hζ a b :=
  rfl

namespace MilnorK2

/-- The homomorphism from symbolic Milnor K₂ to the `n`-th roots of unity induced by the
arithmetic Hilbert norm-residue symbol: `MilnorK2.lift` of
`hilbertNormResidueSteinbergSymbol hζ`. -/
def hilbertNormResidue (hζ : (primitiveRoots n F).Nonempty) :
    MilnorK2 F →* rootsOfUnity n F :=
  lift (hilbertNormResidueSteinbergSymbol hζ)

/-- On the symbol `{a, b}` the homomorphism takes the value `hilbertNormResidue hζ a b`. -/
@[simp]
theorem hilbertNormResidue_symbol (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    hilbertNormResidue hζ (symbol F a b) = KTheory.hilbertNormResidue hζ a b :=
  lift_symbol (hilbertNormResidueSteinbergSymbol hζ) a b

end MilnorK2

end Langlands.KTheory
