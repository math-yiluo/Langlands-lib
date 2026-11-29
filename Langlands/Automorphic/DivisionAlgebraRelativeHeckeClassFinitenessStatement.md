# Finiteness of a Hecke class on a division algebra, relative to a division summand

The module `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement`
defines `IsInDivisionHeckeClass` and states
`DivisionAlgebraRelativeHeckeClassFinitenessStatement`, both in the namespace
`Langlands.Automorphic.DivisionHeckeClass`. It contains no proof.

It is the variant of `DivisionAlgebraHeckeClassFinitenessStatement` (module
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`) in which the reference
representation is an irreducible summand `T₀` of `L²([G'])` itself, instead of a cuspidal
representation of `GL_n`. This is the form of Deligne–Kazhdan–Vignéras (DKV) B.1.d–e used
when the component of an automorphic representation of the division algebra outside the
ramified set is fixed and no corresponding representation of `GL_n` is known yet.

## Library notation

The number field `E`, the central division algebra `A` of dimension `n² = (r + 1)²`, the unit
group scheme `G' = Aˣ`, the canonical `L²([G'])` (`RestrictionSplitCentre.canonicalMeasure`)
with its right action `canonicalL2RightAction`, the charts `s p : E_p ⊗[E] A ≃ M_n(E_p)` and
`sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)`, the local actions `divisionL2LocalAction hG' p (s p hp)` of
`GL_n(E_p)` and the archimedean action `divisionL2InfiniteAction hG' sInf` of `GL_n(E_∞)` on
`L²([G'])`, and `HasSphericalHeckeCharacterOn` are those of the page of
`DivisionAlgebraHeckeClassFinitenessStatement`.

## The definition

`IsInDivisionHeckeClass hG' T₀ Ω s sInf T` holds for closed subspaces `T₀`, `T` of `L²([G'])`
when:

1. at every finite place `p ∉ Ω` there is a character `χ` of the spherical Hecke algebra of
   `GL_n(E_p)` with `HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ`
   and the same for `T₀`. That is, both have nonzero `GL_n(𝒪_p)`-fixed vectors, for the local
   action through the chart, and the Hecke algebra acts on all of them by `χ`;
2. some closed subspace `W ≤ T₀`, irreducible for `divisionL2InfiniteAction hG' sInf`, admits a
   linear isometry `f : W → L²([G'])` with values in `T` that intertwines this action with
   itself.

It is `IsInHeckeClass` of the Library with the space of the cuspidal realization of `GL_n`
replaced by `T₀`, and the action of `GL_n(E_∞)` on `L²([GL_n])` replaced by the action on
`L²([G'])` through `sInf`.

## The statement

`DivisionAlgebraRelativeHeckeClassFinitenessStatement` says the following. Let `E` be a number
field, `r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every nonzero
element is a unit, with `hG'` the connected reductivity of its unit group scheme. Let `Ω` be a
finite set of finite places such that at every `v ∈ Ω` the algebra `E_v ⊗[E] A` is a division
algebra or is isomorphic to `M_{r+1}(E_v)`. Fix charts `s` and `sInf`. Let `T₀` be an
irreducible closed invariant subspace of `L²([G'])` (`IsIrreducibleSubrepresentation`) that is
not finite-dimensional. Let `P : I → Submodule ℂ L²([G'])` be a family of irreducible closed
invariant subspaces whose inclusions form a Hilbert sum (`IsHilbertSum`). Then the set of
`i : I` with `IsInDivisionHeckeClass hG' T₀ Ω s sInf (P i)` is finite.

## Why the statement is true

The argument is that of the page of `DivisionAlgebraHeckeClassFinitenessStatement`, with the
cuspidal representation `π` of `GL_n` replaced by `T₀`.

1. **Factorization.** `[G']` is compact, so every member `T = P i` and `T₀` are admissible
   irreducible unitary representations of `G'(𝔸_E)` and factor as restricted tensor products
   `⊗'_v T_v`.
2. **Components outside `Ω`.** At a finite place `p ∉ Ω`, clause 1 and the fact that an
   irreducible unramified representation is determined by its Hecke character (Getz–Hahn,
   Proposition 7.1.2) give `T_p ≅ T₀,p` through the chart. At infinity `T` is
   `T_∞`-isotypic and `T₀` is `T₀,∞`-isotypic, so the embedding of clause 2 gives
   `T_∞ ≅ T₀,∞`. Hence all members of the class have the components of `T₀` at every place
   outside `Ω`, infinite places included.
3. **One-dimensional members.** A one-dimensional member is a line spanned by `ω ∘ Nrd` for a
   unitary character `ω` of `𝔸_E^× / E^×`. Two such members `ω`, `ω'` have `ω' ω⁻¹` trivial on
   the ideles with trivial components in `Ω` (step 2) and on `E^×`. By weak approximation,
   `ω = ω'`, as in step 3 of the Library page. So at most one member is one-dimensional.
4. **Godement–Jacquet cuspidality.** `T₀` is irreducible and not one-dimensional, so it is
   orthogonal to every line spanned by a reduced-norm character. Thus its automorphic forms
   lie in the Godement–Jacquet cuspidal space `𝒜_0(G', ω_{T₀})` (Godement–Jacquet, printed
   pp. 144 and 146). The same holds for every member that is not one-dimensional.
5. **Comparison by the functional equation.** Apply the global functional equation
   (Godement–Jacquet, Corollary 13.8) to a member `T` that is not one-dimensional and to
   `T₀`. Their factors outside `Ω` agree by step 2. As in DKV B.1.e this gives
   `∏_{v ∈ Ω} γ(s, T_v, ψ_v) = ∏_{v ∈ Ω} γ(s, T₀,v, ψ_v)`, and taking orders at
   `ℓ^{−s} = 0` for each rational prime `ℓ` fixes the weighted sums of the conductor
   exponents `m_v(T) + d_v(T)` over the places of `Ω` above `ℓ` (step 5 of the Library page).
6. **Level bound and finiteness.** Steps 6–8 of the Library page apply verbatim. The local
   conductor bounds hold at the division places of `Ω` (lemma of DKV B.1.d) and at its split
   places (Godement–Jacquet, Jacquet–Piatetski-Shapiro–Shalika, Casselman). They give a common
   compact open subgroup `K` of `G'(𝔸_{E,f})` under which every member has a nonzero fixed
   vector. The intertwiner count of DKV Appendix 2 then bounds the number of members whose
   archimedean component is `T₀,∞`.

Steps 3 and 6 together give finitely many members.

## Derived content and comparison with the sources

- DKV B.1.d prove directly that the division-side sum with a fixed component outside the
  ramified set is finite. In B.1.e, DKV compare automorphic representations of the same
  group `GL(m,D)` and prove finiteness of the completions of a fixed outside factor; the
  case `m = 1` is the unit group of a division algebra. The Library's
  `DivisionAlgebraHeckeClassFinitenessStatement` prescribes its outside factor using a
  cuspidal representation of `GL_n`. This statement prescribes it using an irreducible
  summand `T₀` of `L²([G'])`.
- The hypothesis that `T₀` is not finite-dimensional replaces the genericity of the cuspidal
  representation of `GL_n` used in step 4 of the Library page. It makes `T₀` cuspidal in the
  sense of Godement–Jacquet. One-dimensional members are counted separately (step 3).
- As in the Library statement, members of an arbitrary Hilbert sum decomposition are counted,
  and the components at infinity are compared through a common irreducible constituent.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs
  sur un corps local*, Hermann, 1984 (registered `bdkv-1984-representations-local-field`,
  printed page = PDF page − 4). B.1.d, printed pp. 79–80: the division-side sum is finite,
  with the conductor lemma. B.1.e, printed pp. 80–81: comparison of the global functional
  equations and the finiteness corollary. Appendix 2, printed pp. 108–109: fixed-level double
  cosets and the intertwiner count.
- R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972 (registered `godement-jacquet-1972-zeta-simple-algebras`, printed page =
  PDF page − 10). Printed pp. 144 and 146: `𝒜_0(G, ω)` for division algebras. Theorem 13.8 and
  Corollary 13.8, printed p. 179: the global functional equation.
- J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations* (2024) (registered
  `getz-hahn-2024-automorphic-representations`): Definition 7.1.1 and Proposition 7.1.2,
  printed p. 184.
- The local conductor sources (Jacquet–Piatetski-Shapiro–Shalika 1981, Jacquet 2012,
  Casselman 1995, Bernstein–Zelevinsky 1977) are those listed on the page of
  `DivisionAlgebraHeckeClassFinitenessStatement`.
