import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement

/-! # Whittaker functionals on exceptional representations under inversion of the symbol

For a bimultiplicative pairing `H` and a homomorphism `ψ` on the kernel of the type A Steinberg
projection sending every torus defect to `H⁻¹`, the cover `steinbergKPCocycle hc ψ n hn hA H c` of
`GL_{r+1}` and the cover built from `ψ⁻¹` and `H⁻¹` are the same group with the inclusion of the
coefficients composed with inversion. Genuine representations for a faithful coefficient character
`ε` of one cover are the genuine representations for `ε⁻¹` of the other, and the exceptional
condition, the intertwining integrals and the Whittaker functionals correspond.
`KPExceptionalWhittakerInverseSymbolStatement` asserts the resulting transfer of the conclusion
`KPExceptionalWhittakerExistenceAtCover` of Corollary II.2.6 of Kazhdan–Patterson. The statement is
not proved here.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u

/-- Over a nonarchimedean local field `F`, let `H` be a bimultiplicative pairing with values in
`μ_n(F)` and `ψ` a homomorphism on the kernel of the type A Steinberg projection sending every torus
defect to `H⁻¹`. If the conclusion of Corollary II.2.6 of Kazhdan–Patterson
(`KPExceptionalWhittakerExistenceAtCover`) holds for the cover built from `ψ⁻¹` and `H⁻¹`, then it
holds for the cover built from `ψ` and `H`. -/
def KPExceptionalWhittakerInverseSymbolStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hc : (typeASteinbergProjection (r + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) F))
    (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    ∀ hσ' hσ,
      KPExceptionalWhittakerExistenceAtCover (steinbergKPCocycle hc ψ⁻¹ n hn hA H⁻¹ c) H⁻¹ c hn hA
          hσ' →
        KPExceptionalWhittakerExistenceAtCover (steinbergKPCocycle hc ψ n hn hA H c) H c hn hA hσ

end Langlands.KazhdanPatterson
