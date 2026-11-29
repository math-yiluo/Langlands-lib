import Langlands.KTheory.HilbertNormResidue
import Langlands.KTheory.MilnorK2
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Bases

/-!
# Moore's theorem for continuous bilinear Steinberg symbols on a nonarchimedean local field

C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35
(1968), §3, Definition 3.1 and Theorem 3.1, printed pp. 169–170
(`moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`).
For a nonarchimedean local field the group of all roots of unity is finite of some order `n`,
and every continuous Steinberg symbol with locally compact coefficients is the composite of the
norm residue symbol of order `n` with a unique homomorphism out of that group. This file states
the theorem for bimultiplicative symbols and the arithmetic Hilbert symbol `hilbertNormResidue`,
and does not prove it.
-/

namespace Langlands.KTheory

universe u v

/-- Moore's theorem for a nonarchimedean local field `F`, in either characteristic. Let `n` be
the order of the torsion subgroup of `Fˣ`, the group of all roots of unity in `F`. Then `n` is
positive, `F` has a primitive `n`-th root of unity, and `μₙ(F)` is the whole torsion subgroup.
Every jointly continuous Steinberg symbol with values in a locally compact separable Hausdorff
abelian topological group `A` is a unique homomorphism from the torsion subgroup to `A`
applied to the arithmetic Hilbert symbol of order `n`. For coefficients in `μₙ(F)` the
symbol is the `k`-th power of the Hilbert symbol for exactly one `k < n`. -/
def NonarchimedeanMooreSymbolStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let n := Nat.card (CommGroup.torsion Fˣ)
    0 < n ∧ (primitiveRoots n F).Nonempty ∧ rootsOfUnity n F = CommGroup.torsion Fˣ ∧
    ∀ [NeZero n] (hζ : (primitiveRoots n F).Nonempty),
      (∀ (A : Type v) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
          [LocallyCompactSpace A] [TopologicalSpace.SeparableSpace A] [T2Space A]
          (s : SteinbergSymbol F A),
          Continuous (fun p : Fˣ × Fˣ => s p.1 p.2) →
          ∃! f : CommGroup.torsion Fˣ →* A, ∀ a b : Fˣ,
            s a b = f ⟨(hilbertNormResidue hζ a b : Fˣ),
              isOfFinOrder_iff_pow_eq_one.2
                ⟨n, NeZero.pos n, (mem_rootsOfUnity n _).1 (hilbertNormResidue hζ a b).2⟩⟩) ∧
      ∀ s : SteinbergSymbol F (rootsOfUnity n F),
        Continuous (fun p : Fˣ × Fˣ => s p.1 p.2) →
        ∃! k : ℕ, k < n ∧ ∀ a b : Fˣ, s a b = hilbertNormResidue hζ a b ^ k

end Langlands.KTheory
