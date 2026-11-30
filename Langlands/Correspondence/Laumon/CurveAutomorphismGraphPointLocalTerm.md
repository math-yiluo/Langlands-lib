# The local term of a curve automorphism at one fixed point

Module `Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm`, namespace
`Langlands.Henniart.Laumon`. It imports only
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm` (with the same `open` lines and
the same two removed instances, `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`) and states two propositions in the
universe `u` of `CurveAutomorphismGraphLocalTermStatement`. The module states these propositions
and does not prove them. [Lean source](CurveAutomorphismGraphPointLocalTerm.lean)

## Statements

**`CurveAutomorphismGraphPointLocalTermStatement`.** The binders, the hypotheses, the graph
correspondence, the presentation `F` of its fixed locus, the part `B` with its open and closed
immersion `j : B ⟶ F.F`, and the local term `(traceClass F).localTerm j` are exactly those of
`CurveAutomorphismGraphLocalTermStatement`: `ℓ` a prime, `k` an algebraically closed field of
prime characteristic `p` (`[Fact (ringChar k).Prime]`) with `p ≠ ℓ`, `C` an object of
`Over (Spec k)` that is smooth of relative dimension `1`, proper and integral, `σ : C ≅ C` with
`σ.hom ≠ 𝟙 C`, the graph correspondence `Correspondence.ofGraph 𝟙_ σ.hom v` of the monoidal unit
`𝟙_` of `Dᵇc(C)⟦ℚ̄_ℓ⟧` with `v` the inverse of the monoidal unit isomorphism `𝟙_ ≅ σ^* 𝟙_`
(Mathlib's `Functor.Monoidal.εIso`) of `boundedConstructibleUpperStar`, any presentation `F` of
its fixed locus (weil-conjectures' `Correspondence.FixedLocus`), any `B` over `Spec k` that is
quasi-compact and proper, and any `j : B ⟶ F.F` whose underlying morphism is an open and a
closed immersion. In addition, a point `b` of the underlying scheme of `B` is given together
with the hypothesis that every point of `B` equals `b`, so `B` has exactly one point. The
conclusion is

`(traceClass F).localTerm j = length_{𝒪_{B,b}} 𝒪_{B,b}`

in `End 𝟙_` of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧`, with the `ℕ∞`-valued `Module.length` of the local ring
`B.left.presheaf.stalk b` over itself read in `ℕ` by `ENat.toNat` and cast to `End 𝟙_`.

This is `CurveAutomorphismGraphLocalTermStatement` for the parts `B` with exactly one point:
for such `B` the finite sum `Σᶠ_{b' ∈ B} length 𝒪_{B,b'}` of that statement has the single term
`length 𝒪_{B,b}`, so the first statement is a special case of
`CurveAutomorphismGraphLocalTermStatement`, and the reduction statement below asserts the
converse implication. In words: the local term of the trace class at an isolated fixed point
`x` of `σ` is the multiplicity of `x` as a fixed point, the intersection multiplicity there of
the graph of `σ` and the diagonal (next section), including the nonreduced fixed points
(multiplicity `> 1`).

**`CurveAutomorphismGraphLocalTermPointReductionStatement`.** The implication
`CurveAutomorphismGraphPointLocalTermStatement → CurveAutomorphismGraphLocalTermStatement`, both
in the universe `u`.

## The length of the local ring as an intersection multiplicity

This is the computation of `CurveAutomorphismGraphLocalTerm.md` (section on intersection
multiplicities), read at the single point `b`. Equalizers in `Over (Spec k)` are computed on the
underlying schemes, and `F.ι : F.F ⟶ C` identifies `F.F` with the fixed scheme of `σ`: as `C` is
separated over `k`, it is the pullback of the diagonal `Δ : C → C ×_k C` along the graph morphism
`(𝟙, σ) : C → C ×_k C`, that is, the scheme-theoretic intersection `Γ_σ ∩ Δ` of the graph
`Γ_σ` of `σ` and the diagonal in the smooth surface `C ×_k C`. No point of the fixed scheme lies
over the generic point of `C` (there `σ^♯ ≠ 1` on the function field), so the image `x` of `b`
under `j ≫ F.ι` is a closed point of `C` with `σ(x) = x`; let `z = (x, x)` be the corresponding
point of the diagonal. As `j` is an open immersion, it identifies `𝒪_{B,b}` with the local ring of
`F.F` at `j(b)`, and

`𝒪_{B,b} ≅ 𝒪_{C,x} / (σ^♯ a − a : a ∈ 𝒪_{C,x}) ≅ 𝒪_{C ×_k C, z} / (I_{Γ_σ} + I_Δ)`.

The first quotient is the ring whose length defines `fixedPointMultiplicity σ x` in
`Langlands.Correspondence.Laumon.EulerPoincare`. Since `σ ≠ 1`, the graph and the diagonal are
distinct integral curves on the regular surface `C ×_k C`, hence effective Cartier divisors
without common component, with local equations `f` and `g` at `z`; the second quotient is
`𝒪_{C ×_k C, z} / (f, g)`, whose length is the intersection multiplicity `(Γ_σ · Δ)_z`. The
length of a quotient ring over itself equals its length over `𝒪_{C ×_k C, z}`, and as the
residue field at the closed point `z` is `k`, it is also its dimension over `k`. This ring is
Artinian, so its length is finite and `ENat.toNat` does not change it. Hence the right-hand side
of the first statement is `(Γ_σ · Δ)_z = i_x(σ)`, the multiplicity of the fixed point `x`.

## Source and comparison

Raynaud 1965 (Séminaire Bourbaki, exposé 286), §4 (proof of Théorème 1, Lemme 2), printed
p. 136, the bracketed remark after formula (4): "la formule de Weil provient elle-même d'une
formule de Lefschetz et de l'interprétation des valeurs des caractères d'Artin des groupes
d'inertie `G_{x'}` comme étant des ordres de multiplicité des points fixes de `C'` sous `G`".
There `G` is the Galois group of a finite Galois covering `C' → C` of curves, and `G_{x'}` is the
inertia group (stabilizer) of a point `x'` of `C'`. The fixed-point side of this remark is a
statement about one fixed point at a time: the contribution of a fixed point `x'` of an element
`s ≠ 1` of `G_{x'}` to the Lefschetz formula for `s` is the multiplicity of `x'` as a fixed point
of `s`; up to sign it is the value at `s` of the Artin character of `G_{x'}` (Serre, *Local
Fields*, VI §2, printed p. 99: `a_G(s) = −f · i_G(s)` for `s ≠ 1`, where `f = 1` here as the
residue field `k` is algebraically closed). The first statement is this contribution, with the
contribution of an isolated fixed point read as the local term of the trace class on the open
and closed part of the fixed scheme supported at that point, and the multiplicity read as the
length of the local ring of that part. The comparison of `CurveAutomorphismGraphLocalTerm.md`
with Raynaud's setting (proper smooth curves over an algebraically closed field, one
automorphism `σ ≠ 1` not assumed of finite order, `ℚ̄_ℓ` in place of `ℤ_ℓ`, multiplicities as
lengths of local rings of the fixed scheme, nonreduced fixed points included) applies unchanged.

## The reduction statement

`CurveAutomorphismGraphLocalTermPointReductionStatement` asserts that the one-point case implies
the case of an arbitrary open and closed part `B` of the fixed locus proper over `k`. The
mathematical content is the additivity of local terms over the decomposition of `B` into its
points:

- The fixed scheme of `σ` is a closed subscheme of `C` not containing the generic point
  (previous section), so its points are finitely many closed points of `C`. Since `j ≫ F.ι` is
  an open immersion followed by a closed immersion, `B` has finitely many points, each closed,
  and its underlying space is discrete. So `B` is the disjoint union of finitely many open and
  closed one-point subschemes `B_b`, one for each point `b`.
- Each composite `B_b ⟶ B ⟶ F.F` is an open and a closed immersion, and `B_b`, a closed
  subscheme of `B`, is quasi-compact and proper over `k`.
- The local term along `j` of a Borel–Moore section of `F.F` is the sum of its local terms along
  the composites `B_b ⟶ B ⟶ F.F`. This follows from weil-conjectures'
  `BorelMooreSection.integral_eq_sum_localTerm`: if a scheme proper over `k` is the disjoint
  union of finitely many open and closed subschemes `B_β`, proper over `k`, the integral of a
  Borel–Moore section is the sum of its local terms along the `B_β`. Applied to `F.F` (proper
  over `k` as a closed subscheme of `C`), once for its decomposition into the complement `V` of
  the image of `j` and the image of `j`, and once for its decomposition into `V` and the images
  of the `B_b`, it gives `LT_V + LT_B = LT_V + Σ_b LT_{B_b}`.
- The local ring of `B_b` at its point is the local ring `𝒪_{B,b}`, as `B_b ⟶ B` is an open
  immersion, so the one-point case applied to each `B_b` gives the terms `length 𝒪_{B,b}` of the
  finite sum `Σᶠ_{b ∈ B} length 𝒪_{B,b}` of `CurveAutomorphismGraphLocalTermStatement`.

## Declarations used

`CurveAutomorphismGraphLocalTermStatement` of
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm`; weil-conjectures'
`Correspondence.ofGraph`, `Correspondence.FixedLocus`, `Correspondence.traceClass` and
`BorelMooreSection.localTerm`, and `boundedConstructibleUpperStar` with Mathlib's
`Functor.Monoidal.εIso`, as in that statement. The explanation also cites
`fixedPointMultiplicity` of `Langlands.Correspondence.Laumon.EulerPoincare` and weil-conjectures'
`BorelMooreSection.integral_eq_sum_localTerm`.
