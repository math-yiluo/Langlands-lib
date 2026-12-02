# Henniart's 3.8 for the composite map over totally complex base fields

The module `Langlands.Global.Factors.HenniartCompositeMapTCProof` proves
`Langlands.Global.PoleComparison.HenniartCompositeMapTCStatement.{uF, uK, uW, uP, uE}` as
`Langlands.Global.PoleComparison.henniartCompositeMapTC`, at all five universe levels. The
statement is the totally complex form of the Library's `HenniartCompositeMapStatement`, the
Library's form of Henniart (2000), §3.8 (a)–(c), for the composite map at a p-adic field `K`
([target statement](PoleComparisonTCStatement.md), §1).

## The statement

Let `F` and `E` be number fields in `Type uF` with `E/F` Galois, `F` totally complex and the
adele quotient of `F` compact. Let `c` be an arithmetic fundamental class family, `v` a finite
place of `F`, and `ψ` a nontrivial additive character of `F_v` with the certified pole
comparisons `RelativeCertifiedPoleComparisons F E c v ψ`. Let
`T : weilImage F E c v ≃ₗ[ℤ] automorphicImage F E c v` be a generated positive isometry. Then
for every prime `p` with `residuePrime v = p`, every p-adic field `K : PadicField.{uK} p` and
every `ℚ_p`-algebra isomorphism `f : K ≅ F_v`, the composite map
`henniartCompositeMap F E c v h K f T` satisfies `Correspondence.LatticeMap.HenniartProperties K`.

## Proof

`HenniartCompositeMapTCStatement` is `HenniartCompositeMapStatement` with one more instance
argument, `[NumberField.IsTotallyComplex F]`, placed after `[NumberField F]`. The universe
levels are the same and the rest of the body is identical
([target statement](PoleComparisonTCStatement.md), §3). The proof introduces all the data:
the fields with their eight instance arguments, `c` with `hc`, `v`, `ψ` with `hψ`, `T` with
`hT`, then `p`, its `Fact p.Prime` instance, `h`, `K` and `f`. It then applies the Library
theorem `henniartCompositeMapProperties : HenniartCompositeMapStatement.{uF, uK, uW, uP, uE}`
([its proof](HenniartCompositeMapProof.md)) to `F E c hc v ψ hψ T hT p h K f`. That theorem
holds for every Galois extension of number fields, so the proof never uses the instance that
the base field is totally complex.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`): §§3.7–3.8, the
composite map and its properties, printed p. 451. The differences between the Library's
statement and the source are listed in `HenniartCompositeMapStatement.md`.
