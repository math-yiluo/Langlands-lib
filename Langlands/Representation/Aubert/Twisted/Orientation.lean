import Langlands.Representation.Aubert.SignedCutComplex
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic

/-! The determinant factor of the twisted Aubert complex in decreasing wedge coordinates. -/

noncomputable section

namespace Langlands.Aubert.Twisted

universe uI

/-- Coordinate of a top wedge in the basis ordered from greatest to least.
The index `s` is the set of removed roots, i.e. the complement of `J`. -/
abbrev OrientationLine {ι : Type uI} (_s : Finset ι) := ℂ

variable {ι : Type uI} [LinearOrder ι]

/-- The number of pairs whose order changes under the bijection on removed roots. -/
def inversionCount (a : Equiv.Perm ι) (s : Finset ι) : ℕ :=
  ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ a p.2 < a p.1).card

/-- The coefficient of the reordered top wedge. -/
def orientationSign (a : Equiv.Perm ι) (s : Finset ι) : ℂ :=
  (-1 : ℂ) ^ inversionCount a s

/-- Transport the determinant line by the specified bijection of simple roots. -/
def orientationMap (a : Equiv.Perm ι) (s : Finset ι) :
    OrientationLine s ≃ₗ[ℂ] OrientationLine (s.map a.toEmbedding) :=
  LinearEquiv.smulOfNeZero ℂ ℂ (orientationSign a s) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- Right wedge by the missing basis vector `eᵢ`. The target cut set is `s`. -/
def orientationInsert (s : Finset ι) (i : ι) (_hi : i ∈ s) :
    OrientationLine (s.erase i) ≃ₗ[ℂ] OrientationLine s :=
  LinearEquiv.smulOfNeZero ℂ ℂ (CutComplex.sign s i) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- Compatibility with complementary indexing and each signed arrow, and the
square law in the involutive case. All line coordinates are complex scalars. -/
def OrientationTransportStatement : Prop :=
  ∀ (ι : Type uI) [LinearOrder ι] [Fintype ι] (a : Equiv.Perm ι),
    (∀ J : Finset ι, (Finset.univ \ J).map a.toEmbedding = Finset.univ \ J.map a.toEmbedding) ∧
    (∀ (s : Finset ι) (i : ι) (hi : i ∈ s),
      (s.erase i).map a.toEmbedding = (s.map a.toEmbedding).erase (a i) ∧
      orientationSign a s * CutComplex.sign s i =
        CutComplex.sign (s.map a.toEmbedding) (a i) * orientationSign a (s.erase i) ∧
      ∀ z : OrientationLine (s.erase i),
        orientationMap a s (orientationInsert s i hi z) =
          orientationInsert (s.map a.toEmbedding) (a i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
            (orientationMap a (s.erase i) z)) ∧
    (Function.Involutive a → ∀ (s : Finset ι) (z : OrientationLine s),
      orientationMap a (s.map a.toEmbedding) (orientationMap a s z) = z)

/-- Two roots, standard subset `J = ∅`. Both roots occur in the top wedge. -/
def TwoRootOrientationStatement : Prop :=
  let a := Equiv.swap (0 : Fin 2) 1
  let s := Finset.univ \ (∅ : Finset (Fin 2))
  inversionCount a s = 1 ∧ ∀ z : OrientationLine s, orientationMap a s z = -z

end Langlands.Aubert.Twisted
