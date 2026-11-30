# Local terms of a curve automorphism as lengths of the fixed scheme

Module `Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm`, namespace
`Langlands.Henniart.Laumon`. It imports only `Langlands.Correspondence.Laumon.EulerPoincare`
(with the same `open` lines and the same two removed instances,
`CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`) and states two propositions in the
universe `u` of `CurveAutomorphismLocalTermStatement`. The module states these propositions and
does not prove them. [Lean source](CurveAutomorphismGraphLocalTerm.lean)

## Statements

**`CurveAutomorphismGraphLocalTermStatement`.** Let `ℓ` be a prime, `k` an algebraically closed
field of characteristic `p` prime (`[Fact (ringChar k).Prime]`) with `p ≠ ℓ`, `C` an object of
`Over (Spec k)` that is smooth of relative dimension `1`, proper and integral, and `σ : C ≅ C`
an automorphism over `k` with `σ.hom ≠ 𝟙 C`. Take the graph correspondence
`Correspondence.ofGraph 𝟙_ σ.hom v` of the monoidal unit `𝟙_` of `Dᵇc(C)⟦ℚ̄_ℓ⟧` (legs
`c₁ = 𝟙`, `c₂ = σ`), with coefficient map `v : σ^* 𝟙_ ⟶ 𝟙_` given by the inverse of the
monoidal unit isomorphism `𝟙_ ≅ σ^* 𝟙_` (Mathlib's `Functor.Monoidal.εIso`) of the monoidal
functor `boundedConstructibleUpperStar` (`ofGraph` composes `v` with the inverse of the
identity isomorphism `R(𝟙)^! ≅ 𝟭`, giving the coefficient map `σ^* 𝟙_ ⟶ R(𝟙)^! 𝟙_` of the
correspondence). For every presentation
`F` of its fixed locus (weil-conjectures' `Correspondence.FixedLocus`, an equalizer of `𝟙` and
`σ` in `Over (Spec k)`), every `B` over `Spec k` that is quasi-compact and proper, and every
`j : B ⟶ F.F` whose underlying morphism is an open and a closed immersion, the local term
`(traceClass F).localTerm j` (weil-conjectures' `BorelMooreSection.localTerm`) equals

`Σᶠ_{b ∈ B} length_{𝒪_{B,b}} 𝒪_{B,b}`

as an element of `End 𝟙_` of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧`: the sum over the points of the underlying
scheme of `B` of the `ℕ∞`-valued `Module.length` of the local ring over itself, read in `ℕ` by
`ENat.toNat` and cast to `End 𝟙_`.

The binders, the hypotheses, the correspondence and the local term are exactly those of
`CurveAutomorphismLocalTermStatement`, whose last clause has the same left-hand side and the
right-hand side `Σᶠ_{x ∈ (j ≫ F.ι)(B)} i_x(σ)`, with `i_x(σ) = fixedPointMultiplicity σ x`.

**`CurveAutomorphismLocalTermReductionStatement`.** The implication
`CurveAutomorphismGraphLocalTermStatement → CurveAutomorphismLocalTermStatement`, both in the
universe `u`.

## Source and comparison

Raynaud 1965 (Séminaire Bourbaki, exposé 286), §4 (proof of Théorème 1, Lemme 2), printed
p. 136, the bracketed remark after formula (4): "la formule de Weil provient elle-même d'une
formule de Lefschetz et de l'interprétation des valeurs des caractères d'Artin des groupes
d'inertie `G_{x'}` comme étant des ordres de multiplicité des points fixes de `C'` sous `G`".
There `C'` is the normalization of `C` in a finite Galois extension of its function field with
group `G` (Lemme 2), and formula (4), obtained from Weil's formula for the Galois covering
`C' → C`, is the relation between characters of `ℤ_ℓ(G)`-modules free over `ℤ_ℓ`

`Σ_i (−1)^i H^i(C', ℤ_ℓ) = χ(C) ℤ_ℓ(G) − Σ_{x ∈ C(k)} Art(G, x)`,

where `Art(G, x)` is induced to `G` from a `ℤ_ℓ(G_{x'})`-module, free over `ℤ_ℓ`, whose
character is the Artin character of the stabilizer (inertia group) `G_{x'}` of a point `x'` of
`C'` over `x` (§4, printed p. 135).

In the Lefschetz–Verdier formalism of weil-conjectures,
`Correspondence.trace_globalOperator_eq_sum_localTerm` states: let `X` be quasi-compact and
proper over `k`, `K` an object of `Dᵇc(X)⟦ℚ̄_ℓ⟧` such that `RΓ_c(X, K)` (the image of `K` under
the lower-shriek functor to the point) has a right dual, and `c` an endocorrespondence of `K`
whose ordinary leg `c₂` is proper; let `F` be a presentation of its fixed locus with `F.F` proper
over `k`, and let `j_β : B_β ⟶ F.F` be finitely many open and closed immersions, with each `B_β`
quasi-compact and proper over `k`, whose images are pairwise disjoint and cover `F.F`. Then the
trace of the global operator of `c` on `RΓ_c(X, K)` is the sum over `β` of the local terms
`(traceClass F).localTerm j_β`. For the graph correspondence of `σ` on the curve `X = C`
(proper, hence quasi-compact) with `K = ℚ̄_ℓ`, the leg `c₂ = σ` is an isomorphism and the fixed
locus is a closed subscheme of `C`, hence proper; so, when `RΓ_c(C, ℚ̄_ℓ)` has a right dual,
this theorem is the Lefschetz formula for `σ`. The first statement evaluates these local terms:
the local term on a part `B` is the number of fixed points in `B` counted with
multiplicity, the multiplicity at a fixed point being the length of the local ring of the fixed
scheme there. This is the fixed-point side of Raynaud's remark: with it, the Lefschetz formula
says that the trace of `σ` is the sum of the multiplicities of its fixed points.

The comparison with the source:

- Raynaud's curves are irreducible, smooth and projective over an algebraically closed field `k`
  of characteristic `p` (printed p. 129); here `C` is integral, smooth of relative
  dimension `1` and proper over `k`, and a proper curve over a field is projective.
- The remark concerns the elements `s ≠ 1` of the finite group `G` acting on `C'`, one inertia
  group at a time; the first statement is about one automorphism `σ ≠ 1` and does not assume
  that `σ` has finite order. Applied to `C'` and `σ = s` it gives the local terms of each element
  of `G` separately.
- Raynaud uses `ℤ_ℓ`-coefficients (the Tate module of the Jacobian); the statement uses the
  constant complex `ℚ̄_ℓ`, the unit of `Dᵇc(C)⟦ℚ̄_ℓ⟧`.
- The multiplicity of a fixed point is written as the length of the local ring of the fixed
  scheme, so the nonreduced fixed points (multiplicity `> 1`) are included; in Raynaud's
  situation these are the points `x'` fixed by an `s` in the wild inertia subgroup of `G_{x'}`.

## The length of the local ring as an intersection multiplicity

Equalizers in `Over (Spec k)` are computed on the underlying schemes, so `F.F` is the equalizer of
`𝟙` and `σ` as schemes, and `F.ι` identifies it with a closed subscheme of `C`, the fixed scheme
of `σ`: as `C` is separated over `k`, the equalizer is `C ×_{C ×_k C} C`, the pullback of the
diagonal `Δ : C → C ×_k C` along the graph morphism `(𝟙, σ) : C → C ×_k C`. By the first
projection it is the scheme-theoretic intersection `Γ_σ ∩ Δ` of the graph `Γ_σ` of `σ` and the
diagonal in the smooth surface `C ×_k C`. Its local ring at a point over `x ∈ C` (so `σ(x) = x`)
is `𝒪_{C,x} / (σ^♯ a − a : a ∈ 𝒪_{C,x})`, the ring whose length defines
`fixedPointMultiplicity σ x` in `Langlands.Correspondence.Laumon.EulerPoincare`. No point of the
fixed scheme lies over the generic point of `C`: `σ^♯ ≠ 1` on the function field, so the ideal
`(σ^♯ a − a)` of the local ring at the generic point contains a unit. At a closed fixed point
`x`, with `z = (x, x)` the corresponding point of the diagonal, the same local ring is

`𝒪_{C ×_k C, z} / (I_{Γ_σ} + I_Δ)`.

Since `σ ≠ 1`, the graph and the diagonal are distinct integral curves on the regular surface
`C ×_k C`, hence effective Cartier divisors without common component, with local equations
`f` and `g` at `z`. The intersection multiplicity `(Γ_σ · Δ)_z` of two such curves is the length
of `𝒪_{C ×_k C, z} / (f, g)`, which is the local ring of `Γ_σ ∩ Δ` at `z`. The length of a
quotient ring over itself equals its length over `𝒪_{C ×_k C, z}`, and as the residue field at
the closed point `z` is `k`, it is also its dimension over `k`.

The morphism `j` is an open immersion, so it identifies `𝒪_{B,b}` with the local ring of `F.F`
at `j(b)`. Hence `length 𝒪_{B,b}` is the intersection multiplicity `(Γ_σ · Δ)_z` at the point
`z` below `b`, equal to `i_x(σ)` for the image `x` of `b` in `C`, and the right-hand side of the
first statement is the number of fixed points in `B` counted with multiplicity, the degree of
`B` over `k`. Since `j ≫ F.ι` is injective on points (an open immersion followed by a closed
immersion), the right-hand sides of the first statement and of the last clause of
`CurveAutomorphismLocalTermStatement` agree term by term.

**Conventions.** `ENat.toNat` sends `⊤` to `0` and `finsum` is `0` for an infinite support.
Neither convention matters here: the fixed scheme is a closed subscheme of `C` not containing the
generic point, so its points are finitely many closed points with Artinian local rings, and `B`,
which `j` identifies with an open and closed subscheme of it, has finitely many points, each with
a local ring of finite length.

## The reduction statement

`CurveAutomorphismLocalTermReductionStatement` asserts that the first statement implies all of
`CurveAutomorphismLocalTermStatement`: the finiteness of the fixed points with nonzero
multiplicity, the finiteness of each multiplicity, the uniformizer formula
`i_x(σ) = length 𝒪_{C,x}/(σ^♯ t − t)` at closed fixed points, the description of the image of
every presentation of the fixed locus, and the local-term formula with the multiplicities
`i_x(σ)`. Apart from the local-term formula, these clauses concern only the local geometry of
the fixed points of `σ`; the local-term formula follows from the first statement by the term-by-
term comparison of the previous section.

## Declarations used

`fixedPointMultiplicity` (in the explanation only) and `CurveAutomorphismLocalTermStatement` of
`Langlands.Correspondence.Laumon.EulerPoincare`; weil-conjectures' `Correspondence.ofGraph`,
`Correspondence.FixedLocus`, `Correspondence.traceClass` and `BorelMooreSection.localTerm`, and
`boundedConstructibleUpperStar` with Mathlib's `Functor.Monoidal.εIso`, as in that statement.
The explanation also cites
weil-conjectures' `Correspondence.trace_globalOperator_eq_sum_localTerm`.
