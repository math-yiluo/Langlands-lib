# A uniform level at one place for the Hecke class of a cuspidal representation on a division algebra

Module `Langlands.Automorphic.DivisionHeckeClassPlaceLevelStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionHeckeClassPlaceLevelStatement`, and contains no proof.

In words: let `π` be a cuspidal automorphic representation of `GL_n` over a number field `E`,
`n = r + 1`, let `A` be a central division algebra of dimension `n²` over `E` with unit group
`G' = Aˣ`, and fix a finite set `Ω` of finite places and identifications `E_v ⊗ A ≅ M_n(E_v)` at
the finite places `v ∉ Ω` and at infinity. For every place `v ∈ Ω` there is one open subgroup `U`
of `G'(E_v)` such that every irreducible closed invariant subspace of `L²([G'])` in the Hecke
class of `π` off `Ω` contains a nonzero vector fixed by `U`. This is the bound on the conductors at
one place of `Ω` in the Corollary of Deligne–Kazhdan–Vignéras (DKV), B.1.e.

## Library notation

The notation is that of the module `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`,
which this module imports and whose Markdown describes it in detail.

* `G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` is the unit group scheme of `A`,
  with `hG' : IsConnectedReductive G'`. `L²([G'])` is
  `Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')`, and
  `R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'` is the
  right regular representation of `G'(𝔸_E)` on it.
* `PlaceGroupPoints E G' (.inr v)` is `G'(E_v)` for the finite place `v`, with the topology of
  evaluation of regular functions. `AdelicGroupPoints.ofPlace E G' (.inr v)` includes it into
  `G'(𝔸_E)`, with component `1` at every other place.
* `S : CuspidalOperatorRealization E r` is a cuspidal realization of `GL_n`, with
  `CuspidalPairPoles.IsTrivialOnSplitCentre S`; `π` is the cuspidal automorphic representation it
  realizes and `V_S = cuspidalRealizationClosure E r S`.
* `IsInHeckeClass hG' S Ω s sInf T` says two things. First, at each finite place `p ∉ Ω`, `T` and
  the space of `S` have nonzero vectors fixed by `GL_n(𝒪_p)` (acting on `T` through the chart
  `s p hp`), and the spherical Hecke algebra of `GL_n(E_p)` acts on these vectors by one common
  character. Second, some irreducible closed `GL_n(E_∞)`-invariant `W ≤ V_S` has an isometric
  embedding into `T` that intertwines the actions of `GL_n(E_∞)`. On the side of `G'`, that
  action goes through the chart `sInf`.
* `Langlands.Analysis.IsIrreducibleSubrepresentation ρ V` says that `V` is a nonzero closed
  `ρ`-invariant subspace whose only closed `ρ`-invariant subspaces are `0` and `V`.

## The statement

`DivisionHeckeClassPlaceLevelStatement` is the following proposition. Let

* `E` be a number field with `[CompactSpace (AdeleQuotient E)]`, `r : ℕ`;
* `S : CuspidalOperatorRealization E r` with `IsTrivialOnSplitCentre S`;
* `A` an `E`-algebra (`[Ring A] [Algebra E A] [FiniteDimensional E A]`) with
  `Algebra.IsCentral E A`, `Module.finrank E A = (r + 1) ^ 2` and `∀ a : A, a ≠ 0 → IsUnit a`;
* `hG' : IsConnectedReductive G'`;
* `Ω : Finset (Langlands.Global.FinitePlace E)` such that at every `v ∈ Ω` the algebra
  `E_v ⊗[E] A` is a division algebra or is isomorphic to `M_n(E_v)` as an `E_v`-algebra;
* `s` a family of `E_p`-algebra isomorphisms `E_p ⊗[E] A ≃ M_n(E_p)` for the finite places
  `p ∉ Ω`, and `sInf` an `E_∞`-algebra isomorphism `E_∞ ⊗[E] A ≃ M_n(E_∞)`.

Then for every `v ∈ Ω` there is `U : Subgroup (PlaceGroupPoints E G' (.inr v))` with
`IsOpen (U : Set _)` such that for every `T : Submodule ℂ L²([G'])` with
`IsIrreducibleSubrepresentation R' T` and `IsInHeckeClass hG' S Ω s sInf T` there is `x ∈ T`,
`x ≠ 0`, with `R' (AdelicGroupPoints.ofPlace E G' (.inr v) b) x = x` for all `b ∈ U`.

The hypotheses are those of `DivisionHeckeClassCommonLevelStatement`. That statement asks for one
open subgroup of the whole group `G'(𝔸_{E,f})`. This one asks only for an open subgroup of
`G'(E_v)` at one place `v ∈ Ω`. The subgroup `U` may depend on `v` and on all the data, but not on
`T`.

## Why the statement is true

The argument is steps 1–6 of the Markdown of `DivisionHeckeClassCommonLevelStatement`, followed by
the bound of its step 7 at the place `v`. Fix a nontrivial additive character `ψ = ⊗_w ψ_w` of
`𝔸_E / E`. Let `T` be in the Hecke class.

1. **Factorization.** `T` is an irreducible unitary representation of `G'(𝔸_E)`. Since `A` is a
   division algebra, `[G']` is compact (the Library states this as
   `Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement`), so `T` is admissible and
   factors as a restricted tensor product `⊗'_w T_w` of irreducible unitary representations.
2. **Components outside `Ω`.** As in step 2 of the Markdown of
   `DivisionHeckeClassCommonLevelStatement`, `T_∞` is the archimedean component of `π` transported
   by `sInf`. At each finite `p ∉ Ω`, `T_p` is the unramified component `π_p` transported by `s_p`,
   because an irreducible unramified representation is determined by its Hecke character
   (Getz–Hahn, Proposition 7.1.2).
3. **The case `n = 1`.** Then all members of the Hecke class are one line `ℂ ω`, by weak
   approximation (step 3 of the same Markdown). The kernel of the restriction of `ω` to `G'(E_v)`
   is open and serves as `U`. From now on `n ≥ 2`.
4. **Cuspidality.** All the automorphic forms in `T` lie in the cuspidal space `𝒜_0(G', ω_T)` of
   Godement–Jacquet (printed pp. 144 and 146), because `T` is infinite dimensional (step 4 of the
   same Markdown).
5. **Comparison by the functional equation.** Godement–Jacquet Corollary 13.8 (printed p. 179)
   gives the global functional equations of `T` and of `π`. The local factors agree off `Ω` by
   step 2. Dividing one equation by the other gives
   `∏_{w ∈ Ω} γ(s, T_w, ψ_w) = ∏_{w ∈ Ω} γ(s, π_w, ψ_w)`. Write `ε(s, T_w, ψ_w) = c_w X_w^{m_w(T)}`
   with `X_w = q_w^{−s}`, and let `d_w(T)` be the degree of the polynomial `1 / L(s, T̃_w)` in `X_w`.
   For the rational prime `ℓ` below `v`, taking orders at `ℓ^{−s} = 0` as in DKV B.1.e gives
   `∑_{w ∈ Ω, w | ℓ} f_w (m_w(T) + d_w(T)) = ∑_{w ∈ Ω, w | ℓ} f_w (m_w(π) + d_w(π))`, where
   `q_w = ℓ^{f_w}`.
6. **Local bounds.** By the change-of-character formula of DKV B.1.e (printed p. 80),
   `m_w(T) = a(T_w) + n ord_w(b_w)` for a fixed `b_w` depending only on `ψ_w`. Here `a(τ)` is the
   conductor exponent for an additive character of conductor zero. Every irreducible `τ` has
   `a(τ) ≥ n − 1` at a division place (the lemma of DKV B.1.d) and `a(τ) ≥ 0` at a split place
   (step 6 of the same Markdown). Each `d_w(T)` is nonnegative.
7. **The level at `v`.** In the equality of step 5 every term on the left is bounded below
   independently of `T`, and `f_v > 0`. So `m_v(T)`, and hence `a(T_v)`, is bounded above by a
   constant `M_v` that depends only on `π`, `ψ` and `Ω`. At a division place, `T_v` has a nonzero
   vector fixed by the subgroup `K_m` of DKV B.1.d (`K_{n−1} = 𝒪_D^×`,
   `K_m = 1 + 𝔓_D^{m − n + 1}` for `m ≥ n`) for `m = max(n − 1, M_v)`. At a split place, it has a
   nonzero vector fixed by the principal congruence subgroup of level `max(1, M_v)` (step 6 of
   the same Markdown). Transported to `G'(E_v)`, these groups are open, and they do not depend on
   `T`. Through the factorization of step 1, a nonzero fixed vector in `T_v` gives a nonzero vector
   of `T` fixed by `U` at the place `v`.

## Comparison with the source

DKV B.1.e (printed pp. 80–81) compare the global functional equations of two automorphic
representations of one fixed group `G = GL(m, D)` whose factors agree away from a finite set `S`.
Their Corollary (printed p. 81) bounds the conductors of the components at `S`. It also supplies
a compact open subgroup of the product over `S` under which these components have nonzero fixed
vectors. The statement here keeps one place `v ∈ Ω` and asks for an open subgroup of `G'(E_v)`.
It compares representations on two inner forms, `G'` and `GL_n`, through the Godement–Jacquet
functional equations (Corollary 13.8), as in step 5. That comparison is not in DKV. The split
places in `Ω` are handled by the principal congruence bound of step 6 of the Markdown of
`DivisionHeckeClassCommonLevelStatement`, in place of the newform subgroups invoked in DKV B.1.d.

## Use

The statement is the per-place input from which `DivisionHeckeClassCommonLevelStatement` can be
assembled. There are two other ingredients. The first is the unramified vectors that
`IsInHeckeClass` supplies at the places outside `Ω`. The second is the density of finite-level
vectors in every closed invariant subspace of `L²([G'])` (`Langlands.Global.mem_closure_finiteLevel`).
By this density, each nonzero member `T` has a nonzero vector fixed by some open subgroup of
`G'(𝔸_f)`; that subgroup may depend on `T`. Not every vector of `L²([G'])` is fixed by an open
subgroup of `G'(𝔸_f)`, so the density statement is what is used here. Fixed vectors at finitely
many places can then be combined into one fixed vector, because the local groups commute and `T`
is irreducible.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). The lemma in B.1.d, printed pp. 79–80, gives the conductor criterion for the
  subgroups `K_m` of `D^×`. B.1.e, printed pp. 80–81, compares the global functional equations,
  gives the change-of-character formula and, in its Corollary (printed p. 81), the bound on the
  conductors at the places of `S`.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics 260,
  Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF page −
  10). Theorem 3.3, printed pp. 30–31, gives the nonarchimedean factors. Printed pp. 144 and 146
  define `𝒜_0(G, ω)` and identify it for division algebras. Theorem 13.8 and Corollary 13.8,
  printed p. 179, give the global functional equation.
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Proposition 7.1.2, printed
  p. 184: an unramified representation is determined by its Hecke character.

The split-place bound cited in step 6 relies further on Bernstein–Zelevinsky 1977, Jacquet–
Piatetski-Shapiro–Shalika 1981 with Jacquet's 2012 correction, and Casselman's 1995 notes, with
the locators given in the Markdown of `DivisionHeckeClassCommonLevelStatement`.
