# Two inputs for the archimedean segment diagram at a point

This module states two steps of Mœglin–Waldspurger's proof of §I.11, Proposition (ii),
for `GL_N(ℝ)` and `GL_N(ℂ)`. The implication `SegmentDiagramAtPointReductionStatement`
states that, together with Proposition I.10, the restricted cocycle relation and the
realization of `I(J, t)`, they give `SegmentDiagramAtPointStatement`.
The notation is that of `SegmentDiagramAtPointFor` in
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs`:

- `π_i` (`i < m`) are blocks of `GL_{n_i+1}(F)`, `b_i = k_i / 2`, `λ(t)`
  (`segmentParameter k t`) is the affine segment parameter in `segmentShape n k`,
  and `w` (`segmentReversal k`) reverses every segment.
- For `w' ∈ S_r`, `π' = w'⁻¹π` and `λ'(t) = w'⁻¹λ(t)`. The presentation
  predicates `H₁`, `H₂`, `H₃`, `H₄`, `H₅` and `H₆` describe the restrictions along
  `λ'`, `w'λ'`, `λ'`, `w'λ'`, `λ'` and `ww'λ'` (`IsRestrictedPresentation`) of the
  normalized operators for `ψ_c`:
  `A₁ = N(w', π', λ'(t))`, `A₂ = N(w, w'π', w'λ'(t))`, `A₃ = N(ww', π', λ'(t))`,
  `A₄ = N(σw, w'π', w'λ'(t))`, `A₅ = N(σww', π', λ'(t))` and
  `N(σ, ww'π', ww'λ'(t))`.

Both statements are conjunctions of the `ℝ` and `ℂ` versions with
`realParameterSystem` and `complexParameterSystem`.

## Inclusion of images at `s`

`SegmentImageAtPointFor F S` has these hypotheses:

* the `π_i` are irreducible, admissible, unitarizable and generic;
* `ε ≤ 1`, and each `π_i` has a presentation `δ_1[v_1] × ⋯ × δ_q[v_q]`
  (`IsProductPresentation`) by irreducible admissible discrete series with
  `|v_l| < 1/2` and `ε ≤ 1 − 2|v_l|`;
* `w' ∈ S_r` and `s ∈ ℂ^m`;
* MW's conditions (a) `Re(λ'(s)_{j₁} − λ'(s)_{j₂}) > −ε` for `j₁ < j₂` and
  (c) `Re(s_i − s_j) > −ε` for `i < j`.

It concludes: for every value `A₂(s)` of `A₂` at `s` and every value `A₃(s)` of
`A₃` at `s`, every `A₂(s) g` equals some `A₃(s) f`, as functions on `GL_N(F)`.
These are the
hypotheses of `SegmentDiagramAtPointFor` without the blocks `J_i`, the permutation
`σ` and condition (b), which do not concern `A₂` and `A₃`.

The image of `A₂(s)` is the realized copy of `I(J, s)` (§I.8, p. 633; §I.11,
p. 640), so the conclusion is the surjectivity of `N(ww', π', λ'(s))` onto
`I(J, s)` to which MW reduce §I.11 (ii) ("il s'agit de montrer la surjectivité de
`N(ww', π', λ'(s))`", p. 641). The reverse inclusion follows from the cocycle
relation `A₃ = A₂ ∘ N(w', π', λ'(·))` when `N(w', π', λ'(·))` is holomorphic at `s`.

MW's proof (pp. 641–643) refines each `π_j` into its discrete series `δ^j_i`,
uses condition (a) as in §I.10 to make the auxiliary operators of their diagram
(1) defined at `s`, where they are isomorphisms, uses condition (c) as in §I.10 to
verify condition (P) of §I.8 for the refined data, and uses the irreducibility of
products of unlinked segment representations (§I.9) to identify the image with
`I(J, s)`.

## Holomorphy of `A₄` and `N_σ` at `s`

`SegmentQuotientHolomorphyFor F S` takes the block data of `SegmentRealizationFor`:
irreducible admissible `π_i` and blocks `J_i` with the image witnesses (`J_i` is
isomorphic to the image `J(π_i, -b_i, b_i)` of a value of
`N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`). It also takes `σ, w' ∈ S_r` and `s ∈ ℂ^m`. Its
hypotheses are:

1. MW's condition (b): `σ` is increasing on the positions of each segment,
   `σ(segmentPosition k ⟨i, c₁⟩) < σ(segmentPosition k ⟨i, c₂⟩)` for `c₁ < c₂`,
   exactly as in `SegmentDiagramAtPointFor`;
2. `A₂` is holomorphic at every `t`;
3. `A₁`, `A₃` and `A₅` are holomorphic at `s`;
4. the conclusion of the inclusion statement at `s`: every `A₂ g`, for a value of
   `A₂` at `s`, equals some `A₃ f`, for any value of `A₃` at `s`.

It concludes that `A₄` is holomorphic at `s`, and that `N_σ` is holomorphic at `s`
for every family `E` with the three properties of the realization:
`E(t) : I(J, t) → I(ww'π', ww'λ'(t))` given by one linear map on the compact charts,
injective for every `t`, with range equal to the range of every value of `A₂` at
`t`. As in `SegmentQuotientFactorizationFor`, a presentation `Q` presents `N_σ` if
there is a restricted presentation `P₆` of `N(σ, ww'π', ww'λ'(t))` with
`P₆.den t • Q.num t f = Q.den t • P₆.num t (E t f)` for all `t` and `f`.

This is MW's argument for Lemma I.8 (i)–(ii), p. 634, which §I.11 (ii) repeats ("comme en
I.8", p. 641). MW's Lemma I.8 assumes that `σ` is increasing on each segment, so that
`N(σ, ww'π', ·)` is defined as a meromorphic operator along `ww'λ'`. MW derive the
holomorphy at `s` of the arrows starting at `I(π', λ'(s))`, `A₁` among them, from their
condition (*) and §I.1 (2), and in §I.11 from condition (a) as in Proposition I.10.
The same source gives the factorization `A₃(s) = A₂(s) ∘ A₁(s)`. Here these
holomorphies are hypotheses.

The argument runs as follows. All the induced representations are realized on spaces
independent of the parameter. In the compact picture `E(t)` is one injective linear
map. Near `s`, the cocycle relation §I.1 (1) gives `A₃(t) = A₂(t) ∘ A₁(t)`. So the image
of `A₃(t)` lies in `E(t)(I(J, t))`, and `E(t)⁻¹ A₃(t)` is holomorphic near `s`. By
hypothesis 4 it is surjective at `s`. On each finite-dimensional `K`-isotypic subspace
it therefore has a right inverse `i(t)`, holomorphic near `s`. This `i(t)` is a linear
map `I(J, t) → I(π', λ'(t))` with `A₃(t) ∘ i(t) = E(t)`, not a morphism of
representations. Then
`N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ A₃(t) ∘ i(t) = N(σww', π', λ'(t)) ∘ i(t)` is
holomorphic at `s`. Finally `A₄ = N_σ ∘ E⁻¹ ∘ A₂` by the commutativity of the
diagram, and `E(t)⁻¹ A₂(t)` is holomorphic wherever `A₂` is.

The statement does not assume that a family `E` exists. The holomorphy of `A₄` is
obtained through such a family, and `SegmentRealizationFor` asserts that one exists
for the same data. Holomorphy in the sense of `IsHolomorphicAt` asks for one
presentation of the whole family whose denominator does not vanish at `s`. The
argument above works one `K`-type at a time, so a proof has to pass from it to such
a presentation.

Condition (b) cannot be omitted. Take `m = 1` and one segment of length two (`k = 1`) on
the trivial character `π` of `GL_1(ℝ)`, with `w' = 1` and `σ = w` the transposition.
Then `A₃ = A₂ = N(w, π[1/2] ⊗ π[-1/2])` and `A₁ = A₄ = A₅ = N(1)`, and the inclusion
holds trivially. The image of each value of `A₂` is the twist of the trivial
representation `J` of `GL_2(ℝ)`, so the value has a nonzero kernel. The cocycle relation
`N(σ, wρ) ∘ N(w, ρ) = N(σw, ρ) = N(1)` therefore prevents `N(σ, ww'π', ·)` from being
regular at any point `ww'λ'(t)`, where the argument of the exchanged pair is `−1`.
So `N(σ, ww'π', ww'λ'(·))` has no restricted presentation. For the realization `E` of
the one-dimensional `J`, `N_σ` is then holomorphic at no point.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.8, printed pp. 633–634, for the
realization and the right-inverse argument, §I.9 for irreducibility, §I.10, printed
p. 639, for the bound, and §I.11, Proposition and proof, printed pp. 640–643.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
