# The Jacquet integrals on the genuine principal series

`KPWhittakerIntegralStatement` states the facts about the Jacquet integrals `λ_η` in §I.3 of
Kazhdan and Patterson (pp. 74–75). Let `F` be a nonarchimedean local field containing a primitive
`n`-th root of unity, with `n ≠ 0` in `F`. Consider the parameter-`c` cover of `GL_{r+1}(F)` and
a genuine principal series `V(ω')` whose central character `ω` is dominant. For each element `η`
of the covered torus `H̃`, the integral

`⟨λ_η, f⟩ = ∫_{N₊} \overline{e(n)} f(η w₀^{-1} n) dn`

converges absolutely and defines a Whittaker functional. These functionals satisfy
`λ_{hη} = (ω'δ^{1/2})(h) λ_η` for `h ∈ H̃_*`; Lemma I.3.1 separates them; and they span the space
of Whittaker functionals. Unlike Theorem I.3.5, no hypothesis on the residue characteristic is
made.

## The integral

`kpWhittakerBorel σ D hn` is the Borel measurable structure on `kpWhittakerSubgroup σ D hn`, the
lifted upper unipotent group, for the subspace topology of the cover given by the local
splitting `D`.

`kpWhittakerIntegrand hn P ψ η g f` is the function
`u ↦ conj(θ(u)) · P.scalarValue hn f (η g⁻¹ u)` on the lifted upper unipotent group. Here `θ` is
`kpWhittakerCharacter σ D hn ψ`, the standard generic character `x ↦ ψ(∑_i x_{i,i+1})` pulled back
along the projection, and `conj` is complex conjugation. `P.scalarValue hn f x` is the value at
`x` of `f`, read through the evaluation at `1` of the finite-dimensional torus representation in
which `f` takes values.

`HasKPWhittakerIntegral hn P ψ η g μ ℓ` says that for every `f` in the genuine normalized
principal series of `P`, the integrand is integrable for `μ` and `ℓ f` is its integral. Thus the
integral determines `ℓ`.

`kpWhittakerShiftFactor hn P h` is the product of the inducing character `P.character h` and the
half modulus of the lifted upper triangular parabolic at `h`, that is `(ω'δ^{1/2})(h)`. Left
translation by `h` multiplies scalar values of the genuine normalized principal series by this
factor. Kazhdan and Patterson write `μ(h) = |h^ρ|` for `δ^{1/2}` and `(ω'μ)(h)` for the factor;
on p. 58 the space `V(ω')` consists of the smooth functions with `f(bg) = (ω'μ)(b) f(g)` for `b`
in `B̃_* = H̃_* N₊^*`.

## The statement

`KPWhittakerIntegralAtCover σ H c hn hA hσ` is the assertion at one cover. Here `σ` is a central
cocycle on `GL_{r+1}(F)` with values in `μ_n(F)` whose restriction to the diagonal torus is the
Kazhdan–Patterson pairing `torusPairing H c` (premise `hσ`). The assertion quantifies over:

- a local splitting datum `D`, which gives the cover its topology;
- a faithful coefficient character `ε`;
- an inducing datum `P` (a continuous character of a maximal abelian subgroup of the covered
  torus with coefficient action `ε`);
- a field unit `π` of valuation order one with
  `‖kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j π‖ < 1` for all `i < j`;
- a lift `g` of the permutation matrix of the longest element `Fin.revPerm`;
- a Haar measure `μ` on the lifted upper unipotent group;
- a nontrivial unitary additive character `ψ`.

The condition on `π` is the convergence condition of `KPIntertwiningConvergenceAtCover` for the
longest element, which inverts every pair `i < j`. As explained on the page of
`KPIntertwiningConvergenceStatement`, writing `|ω|` through real exponents `t_1, …, t_{r+1}`, it
says `t_i > t_j` for all `i < j`. This is the definition of a dominant `ω` on p. 59.

The conclusion is that some family
`ℓ : leviPreimage (BlockShape.singletons (r + 1)) σ → Module.Dual ℂ (P.principalSeries hn).obj`,
indexed by the covered torus, satisfies:

1. `HasKPWhittakerIntegral hn P ψ η.val g μ (ℓ η)` for every `η`: `ℓ η` is the absolutely
   convergent Jacquet integral at `η`.
2. Every `ℓ η` lies in `kpWhittakerFunctionals σ D hn ψ (P.principalSeries hn).obj.representation`,
   the linear forms with `ℓ(ρ(x) v) = θ(x) ℓ(v)` on the lifted upper unipotent group.
3. `ℓ (h.val * η) = kpWhittakerShiftFactor hn P h • ℓ η` for every `h` in the maximal abelian
   subgroup `P.subgroup` and every `η`.
4. For every `η` there is an `f` with `ℓ η' f ≠ 0 ↔ η'⁻¹ * η ∈ P.subgroup` for every `η'`.
5. `Submodule.span ℂ (Set.range ℓ)` is the whole space of Whittaker functionals.

`KPWhittakerIntegralStatement` asserts this for the covers of Kazhdan and Patterson. Its binders
are those of `KPIntertwiningConvergenceStatement` with rank `r + 1`:

- `n ≠ 0` in `F`, and a primitive `n`-th root of unity in `F`;
- the arithmetic Hilbert symbol `KTheory.hilbertNormResiduePairing` or its inverse as `H`;
- the centrality of the Steinberg kernel, and a homomorphism `ψ` from it to `μ_n(F)` with root
  defects `H(x, y)^{-1}`;
- the cocycle `steinbergKPCocycle` with parameter `c`, and any proof `hσ` of its diagonal
  formula.

The second `ψ` of the cover-level assertion, the additive character, is a different variable;
the global statement only supplies the cover.

## Relation to Kazhdan and Patterson

- **The integral.** On p. 74 the functional is `⟨λ_η, f⟩ = ∫_{N₊^*} \overline{e(n)} f(η w₀^{-1} n) dn`,
  where `N₊^*` is the lifted upper unipotent group and `e(n) = ψ₀(∑_i n_{i,i+1})`. Item 1 is this
  integral with `g⁻¹` for `w₀^{-1}`. The integral exists for dominant `ω` "as in Lemma I.2.3 b)":
  the same estimate proves the absolute convergence of the long intertwining integral.
- **The lift of `w₀`.** Kazhdan and Patterson identify the permutation matrices with their images
  under the section `s` of §0.1 (p. 58), so their `w₀` is one particular lift. The statement takes
  every lift `g` of the permutation matrix of `w₀`. Any two lifts differ by an element `ζ` of
  `μ_n(F)`. This element is central and the representation is genuine, so replacing `g` by `gζ`
  multiplies every `ℓ η` by the same nonzero scalar `ε(ζ)^{-1}`, which items 2–5 do not see.
  Changing the Haar measure also rescales every `ℓ η` by one positive constant.
- **Whittaker functionals.** Kazhdan and Patterson ask that `π'(n)λ = \overline{e(n)} λ`, with
  the dual action `⟨π'(g)λ, v⟩ = ⟨λ, π(g)^{-1} v⟩`. Since `e` is unitary, this is
  `λ(π(n)v) = e(n) λ(v)`, the condition of item 2. The source then says "Clearly `λ_η` satisfies
  the above condition".
- **Translation.** The source states `λ_{hη} = (ω'μ)(h) λ_η` for `h ∈ H̃_*` and `η ∈ H̃`. Here
  `H̃_*` is the maximal abelian subgroup on which `ω'` is defined, `P.subgroup` in the
  statement, and `ω'μ` is the inducing character times `δ^{1/2}`. This is item 3.
- **Lemma I.3.1.** "There exists `f_η ∈ V(ω')` so that `λ_{η'}(f_η) ≠ 0` if `η'^{-1}η ∈ H̃_*`, and
  `= 0` if `η'^{-1}η ∉ H̃_*`." This is item 4.
- **Spanning.** Lemma I.3.2 (p. 75) gives `dim Wh(V(ω')) = Card(H̃_*\H̃)`, and the source
  concludes: "Thus if `ω` is dominant the `λ_η` (`η ∈ H̃_*\H̃`) span the vector space
  `Wh(V(ω'))`." This is item 5. By item 3 the span of all `ℓ η` equals the span over a set of
  coset representatives.
- **Inducing data.** The source fixes a maximal abelian subgroup `H̃_*` and an extension `ω'` of
  `ω`. The statement takes every maximal abelian subgroup, every extension and every faithful
  coefficient character.
- **The additive character.** The source fixes a nontrivial `ψ₀`; the statement takes every
  nontrivial unitary additive character.

### The proof in the source

For Lemma I.3.1 (p. 75), choose representatives `R` of `H̃_*\H̃` and a small open compact
subgroup `L`. For `η ∈ R` the function `f_η` is `f_η(b η l w₀) = (ω'μ)(b)` for `b ∈ B̃_*` and
`l ∈ L`, and `0` off `B̃_* η L w₀`. In the proof the integral is written with `w₀` in place of
`w₀^{-1}`: `⟨λ_{η'}, f_η⟩ = ∫ f_η(η' w₀ n) \overline{e(n)} dn`. It receives a contribution only
when `(η^{-1}η')(w₀ n w₀^{-1}) ∈ B̃_* L`. For small `L` this forces `w₀ n w₀^{-1} ∈ L` and
`η^{-1}η' ∈ H̃_*`. When `η' = η`, the integral is the volume of `N₊^* ∩ w₀^{-1} L w₀`, which is
nonzero. Lemma I.3.2 is proved by citing Theorem 5.2 of Bernstein and Zelevinsky (reference [3]
of the source) for the equivalent statement `dim φ^e(V(ω')) = Card(H̃_*\H̃)` about the
`e`-localization. Item 4 shows that the `λ_η` over coset representatives are linearly
independent, so by the dimension count they span.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §I.1, printed p. 57 (PDF p. 24): the maximal abelian subgroup `H̃_*` of `H̃`.
- §I.1, printed p. 58 (PDF p. 25): the function `μ`, the group `B̃_*` and the space `V(ω')`.
- §I.1, printed p. 59 (PDF p. 26): dominant central characters.
- §I.3, printed p. 74 (PDF p. 41): Whittaker functionals, the integrals `λ_η`, their translation
  rule and the statement of Lemma I.3.1.
- §I.3, printed p. 75 (PDF p. 42): the proof of Lemma I.3.1, Lemma I.3.2 and the spanning
  assertion.
