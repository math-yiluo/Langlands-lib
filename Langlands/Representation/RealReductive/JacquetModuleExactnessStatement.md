# Exactness of the Jacquet module

`JacquetModuleExactnessStatement` is the right exactness of Wallach's Jacquet module
functor `V ↦ j(V) = V^*[𝔫]` (module `Langlands.Representation.RealReductive.JacquetModule`).
The file states the proposition and does not prove it.

## The Lean statement

For a linear real reductive group `R`, a parabolic pair `P`, a `(𝔤_ℂ, K)`-module `X`, a
`(𝔤_ℂ, K)`-module `Y` that is finitely generated over the enveloping algebra `U(𝔫_ℂ)` of the
complexified nilradical (`Y.IsNilradicalFinitelyGenerated P`, module
`Langlands.Representation.RealReductive.ComplexNilradical`), and an injective linear map
`f : X → Y` that intertwines the actions of `K` and of `𝔤_ℂ` (`X.IsIntertwiner Y f`), every
`λ ∈ X.jacquetModule P` has the form `μ ∘ f` with `μ ∈ Y.jacquetModule P`. The modules `X`
and `Y` may live in different universes `w` and `w'`.

No hypothesis is put on `X` beyond the injective intertwiner, and none on `R` or `P`.

## Source

Wallach, *Real Reductive Groups I* (1988), Theorem 4.1.5 (2), printed p. 111: if
`0 → A → B → C → 0` is an exact sequence of finitely generated admissible
`(𝔤, K)`-modules, then `0 → j(C) → j(B) → j(A) → 0` is exact, the maps being restrictions of
transposes. Wallach notes that exactness at `j(C)` and `j(B)` is easy, so that the content of
the theorem is the surjectivity of `j(B) → j(A)`, and reduces to the case of a submodule
`A ⊆ B`: every `μ ∈ j(A)` extends to an element of `j(B)`. This is the proposition stated
here, with the submodule given by the injective intertwiner `f`.

Wallach's proof uses that `B` is finitely generated over `U(𝔫)` (Corollary 3.7.2, printed
p. 96, the theorem of Osborne) and the Artin–Rees property of the ideal `𝔫U(𝔫)`
(Proposition 0.6.4, printed p. 15), which give a `p` with `𝔫^{p+k} B ∩ A ⊆ 𝔫^k A`; a form on
`A` vanishing on `𝔫^k A` then extends to a form on `B` vanishing on `𝔫^{p+k} B`.

The statement here takes the finite generation over `U(𝔫_ℂ)` as its hypothesis instead of
Wallach's "finitely generated admissible". That is the only property of `B` the argument
uses. For a minimal parabolic pair in inner type, `OsborneFiniteGenerationStatement` (module
`Langlands.Representation.RealReductive.OsborneFiniteGenerationStatement`) says that every
finitely generated admissible module has it, so with that statement the proposition gives
Wallach's Theorem 4.1.5 (2). The Artin–Rees step uses only that `𝔫_ℂ` is a
finite-dimensional nilpotent Lie algebra, which holds for the nilradical of every parabolic
pair, so the statement does not assume `P.IsMinimal` or `R.IsInnerType`.
