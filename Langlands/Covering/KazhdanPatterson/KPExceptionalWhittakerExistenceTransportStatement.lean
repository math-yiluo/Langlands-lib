import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement

/-! # Corollary II.2.6 of Kazhdan–Patterson along isomorphisms of local fields

Kazhdan and Patterson (Metaplectic forms, §II.2, Corollary II.2.6, p. 127) cite Theorems I.3.5
and II.2.5. When `|n|_F = 1`, Theorem I.3.5 applies directly, including in positive
characteristic under the roots-of-unity hypothesis. When `|n|_F ≠ 1`, applying Theorem II.2.5
through a realization of `F` as a finite completion `k_v` of a totally imaginary number field
containing the `n`-th roots of unity uses transport along the resulting isomorphism of
topological fields. The paper leaves this transport implicit.

`KPExceptionalWhittakerExistenceAt F r n` is the conclusion of
`KPExceptionalWhittakerExistenceStatement` at the field `F`, the group `GL_{r+1}(F)` and the
degree `n`: its body after the binders `F`, `r` and `n`.
`KPExceptionalWhittakerExistenceTransportStatement` says that this conclusion passes from `F` to
`F'` along a ring isomorphism `F ≃+* F'` that is a homeomorphism.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v

/-- The conclusion of Kazhdan–Patterson, Corollary II.2.6, at the local field `F`, the group
`GL_{r+1}(F)` and the degree `n`: the body of `KPExceptionalWhittakerExistenceStatement` after
its binders `F`, `r` and `n`. For the cover built from the Hilbert symbol of `F` or its inverse
with any parameter `c`, the space of Whittaker functionals on every exceptional representation
is nonzero when `kpFreeDotOrbitImageCount (r + 1) n c` is positive, and has dimension `1` when
that number is `1`. -/
def KPExceptionalWhittakerExistenceAt (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) [NeZero n] : Prop :=
  ∀ (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (r + 1) F).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) F))
      (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ

/-- The conclusion of Kazhdan–Patterson, Corollary II.2.6, is invariant under isomorphisms of
local fields: if `e : F ≃+* F'` is a ring isomorphism between nonarchimedean local fields that
is continuous with continuous inverse, then for every `r` and every positive `n` the conclusion
`KPExceptionalWhittakerExistenceAt F r n` at `F` implies the conclusion
`KPExceptionalWhittakerExistenceAt F' r n` at `F'`. -/
def KPExceptionalWhittakerExistenceTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (F' : Type v) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] (e : F ≃+* F'), Continuous e → Continuous e.symm →
    ∀ (r n : ℕ) [NeZero n],
      KPExceptionalWhittakerExistenceAt F r n → KPExceptionalWhittakerExistenceAt F' r n

end Langlands.KazhdanPatterson
