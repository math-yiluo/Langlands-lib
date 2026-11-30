# A uniform level at one place for the summands of `L²([G'])` with prescribed components

Module `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionOutsideComponentsPlaceLevelStatement`, and contains no proof.

In words: for the unit group `G' = Aˣ` of a central division algebra `A` over a number field `E`,
prescribe the components outside a finite set `Ω` of finite places of an irreducible summand of
`L²([G'])`. At the finite places `p ∉ Ω` they are prescribed by spherical Hecke characters
`χ_p`, and at the archimedean place by an irreducible representation `σ` of `G'(E_∞)`. Then at
each place `v ∈ Ω` one open subgroup `U` of `G'(E_v)` fixes a nonzero vector in every irreducible
summand with these components. This is the content of the Corollary of Deligne–Kazhdan–Vignéras
(DKV) B.1.e for the group `GL(1, A) = G'`, one place of `Ω` at a time.

## Library notation

The number field `E`, the central division algebra `A` of dimension `n² = (r + 1)²`, the unit
group scheme `G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, the canonical
`L²([G'])` (`RestrictionSplitCentre.canonicalMeasure`) with its right action
`R' = canonicalL2RightAction E G' centralSplitTorusCharacter hG'`, the charts
`s p : E_p ⊗[E] A ≃ M_n(E_p)` for the finite places `p ∉ Ω`, the local actions
`divisionL2LocalAction hG' p (s p hp)` of `GL_n(E_p)` on `L²([G'])` and the predicate
`HasSphericalHeckeCharacterOn` are those of the page of
`DivisionAlgebraHeckeClassFinitenessStatement` (module
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`). Moreover:

* `PlaceGroupPoints E G' (.inr v)` is the group `G'(E_v)` of points over the completion at the
  finite place `v`, with the topology defined by the evaluation of regular functions in the
  local field (module `Langlands.Global.AdelicGroupLocalPoints`).
  `AdelicGroupPoints.ofPlace E G' (.inr v)` includes it in `G'(𝔸_E)`, with component `1` at
  every other place (module `Langlands.Global.AdelicLocalInclusion`).
* `InfiniteAdelicGroupPoints E G'` is `G'(E_∞)`, and `AdelicGroupPoints.ofInfinite` includes it
  in `G'(𝔸_E)` with finite component `1` (module `Langlands.Global.AdelicGroupProduct`).
* `Langlands.Analysis.IsIrreducibleSubrepresentation ρ V` (module
  `Langlands.Representation.Unitary.DiscretePart`) says that `V` is a nonzero closed `ρ`-invariant
  subspace whose only closed `ρ`-invariant subspaces are `0` and `V`.

## The statement

`DivisionOutsideComponentsPlaceLevelStatement` is the following proposition. Let `E` be a number
field, `r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every nonzero
element is a unit, with `hG'` the connected reductivity of its unit group scheme `G'`. Let `Ω` be
a finite set of finite places such that at every `v ∈ Ω` the algebra `E_v ⊗[E] A` is a division
algebra or is isomorphic to `M_{r+1}(E_v)`. Fix charts `s p hp : E_p ⊗[E] A ≃ M_{r+1}(E_p)` for
the finite places `p ∉ Ω`, and characters
`χ p hp : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ`. Let `σ` be a
representation of `G'(E_∞)` on a complex Hilbert space `H` with
`IsIrreducibleSubrepresentation σ ⊤`. Then for every `v ∈ Ω` there is a subgroup `U` of
`G'(E_v)`, open, such that every subspace `T` of `L²([G'])` with

* `IsIrreducibleSubrepresentation R' T`,
* `HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T (χ p hp)` for every finite
  place `p ∉ Ω`, and
* a linear isometry `f : H →ₗᵢ[ℂ] L²([G'])` with values in `T` and
  `f (σ g x) = R'(ofInfinite g) (f x)` for all `g ∈ G'(E_∞)`, `x ∈ H`,

contains some `x ≠ 0` with `R'(ofPlace (.inr v) b) x = x` for all `b ∈ U`.

The subgroup `U` depends on `v` and on the prescribed data `χ`, `σ`, but not on `T`. No
archimedean chart is assumed: `A` may ramify at real places. The hypothesis on `Ω` is the
hypothesis of DKV's Corollary on the group `G_S`.

## Why the statement is true

The argument is that of the Corollary of DKV B.1.e, applied to two members of the class on the
same group `G'`. Its local ingredients are those of steps 5–7 of the page of
`DivisionAlgebraHeckeClassFinitenessStatement`. Call a subspace `T` satisfying the three
hypotheses a *member*. Fix `v ∈ Ω`. If there is no member, any open `U` will do. Fix a nontrivial
additive character `ψ = ⊗_w ψ_w` of `𝔸_E / E`.

1. **Factorization.** `[G']` is compact (the Library's `divisionAlgebraUnitsCompactQuotient`,
   module `Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof`). A member `T` is an
   irreducible unitary representation of `G'(𝔸_E)`, so `T ≅ T_∞ ⊗̂ T^∞` (Getz–Hahn,
   Theorem 6.6.1). Its `K`-finite vectors form an irreducible admissible module (Theorem 6.6.2).
   By Flath's theorem (Theorem 5.7.1), the finite part is a restricted tensor product
   `⊗'_p T_p` of irreducible admissible representations of the groups `G'(E_p)`.
2. **Components outside `Ω`.** At a finite place `p ∉ Ω`, the second hypothesis says that
   `T_p ∘ (s p hp)⁻¹` is unramified with Hecke character `χ p hp`. An irreducible unramified
   representation is determined by its Hecke character (Getz–Hahn, Proposition 7.1.2). At
   infinity, `G'(E_∞)` acts on `T ≅ T_∞ ⊗̂ T^∞` by `T_∞ ⊗ I`. The bounded operators commuting
   with it are the operators `I ⊗ B` (Folland, Theorem 7.11), so every irreducible closed
   `G'(E_∞)`-invariant subspace of `T` is equivalent to `T_∞`. The isometry `f` embeds the
   irreducible `σ` as such a subspace, so `σ ≅ T_∞`. Hence any two members have isomorphic
   components at every place outside `Ω`, the infinite places included. `Ω` contains no infinite
   place, as in the Lemma of DKV B.1.e.
3. **One-dimensional members.** A one-dimensional member is a line spanned by a continuous
   unitary character `χ` of `G'(𝔸_E)` trivial on `G'(E)`. For two such members `χ`, `χ'`, the
   ratio `μ = χ' χ⁻¹` is trivial on `G'(E)` and, by step 2, on `G'(E_w)` for every place `w ∉ Ω`.
   Since `A` is dense in `∏_{w ∈ Ω} E_w ⊗ A`, `Aˣ = A ∖ {0}` is dense in the open subset
   `∏_{w ∈ Ω} (E_w ⊗ A)ˣ` (weak approximation). So `G'(E) · ∏'_{w ∉ Ω} G'(E_w)` is dense in
   `G'(𝔸_E)`, and `μ = 1`. Thus at most one member is one-dimensional. For `n = 1` every member
   is one-dimensional, and the statement follows from step 7 below.
4. **Godement–Jacquet cuspidality.** Let `n ≥ 2` and let `T` be a member that is not
   one-dimensional. For a division algebra, Godement–Jacquet's cuspidal space `𝒜_0(G', ω)`
   consists of the automorphic forms orthogonal to the reduced-norm characters `g ↦ ω_1(ν(g))`
   (printed pp. 144 and 146). The lines spanned by such characters in `L²([G'])` are irreducible
   invariant subspaces. The orthogonal projection of `T` to one of them is zero, since its kernel
   is closed and invariant and `dim T > 1`. So the automorphic forms in `T` lie in
   `𝒜_0(G', ω_T)`.
5. **Comparison by the functional equation.** Fix a member `T₁` that is not one-dimensional, and
   let `T` be another. Godement–Jacquet, Corollary 13.8 (printed p. 179), gives the global
   functional equations of `T` and of `T₁`. Their local factors agree outside `Ω` by step 2. As
   in the Lemma of DKV B.1.e and in step 5 of the page of
   `DivisionAlgebraHeckeClassFinitenessStatement`, this gives
   `∏_{w ∈ Ω} γ(s, T_w, ψ_w) = ∏_{w ∈ Ω} γ(s, T₁,w, ψ_w)`. Write
   `ε(s, T_w, ψ_w) = c_w q_w^{−s m_w(T)}` and let `d_w(T) ≥ 0` be the degree of the inverse of
   `L(s, T̃_w)` in `q_w^{−s}`. For each rational prime `ℓ`, taking orders at `ℓ^{−s} = 0` gives
   `∑_{w ∈ Ω, w | ℓ} f_w (m_w(T) + d_w(T)) = ∑_{w ∈ Ω, w | ℓ} f_w (m_w(T₁) + d_w(T₁))`, with
   `q_w = ℓ^{f_w}`.
6. **Local conductor bounds.** For an irreducible representation `τ` of `G'(E_w)`, `w ∈ Ω`, let
   `a(τ)` be the exponent of `q_w^{−s}` in `ε(s, τ, ψ_w⁰)` for an additive character `ψ_w⁰` of
   conductor zero, trivial on `𝒪_w` and nontrivial on `𝔭_w⁻¹`. If `ψ_w(y) = ψ_w⁰(b_w y)`, the
   change-of-character formula of DKV B.1.e (printed p. 80) gives
   `m_w(T) = a(T_w) + n ord_w(b_w)`, a shift depending on `ψ_w` only. At a division place, the
   lemma of DKV B.1.d (printed pp. 79–80) gives `a(τ) ≥ n − 1`, and the groups
   `K_{n−1} = 𝒪_D^×` and `K_m = 1 + 𝔓_D^{m − n + 1}` for `m ≥ n` have the property that `τ` has a
   nonzero `K_m`-fixed vector when `m ≥ a(τ)`. At a split place, step 6 of the page of
   `DivisionAlgebraHeckeClassFinitenessStatement` gives `a(τ) ≥ 0` and a nonzero vector fixed by
   the principal congruence subgroup of level `max(1, a(τ))`.
7. **A uniform level at `v`.** By step 5, for each rational prime `ℓ` the sum
   `∑_{w ∈ Ω, w | ℓ} f_w (m_w(T) + d_w(T))` is the same for all members `T` that are not
   one-dimensional. By step 6, each `m_w(T)` is bounded below independently of `T`, and
   `d_w(T) ≥ 0`. So for `w ∈ Ω` above `ℓ`, `f_w m_w(T) ≤ f_w (m_w(T) + d_w(T))` is at most that
   sum minus the lower bounds of the other terms `f_u (m_u(T) + d_u(T))`, `u | ℓ`, `u ≠ w`. Hence the
   exponents `m_w(T)`, and with them the `a(T_w)`, are bounded above independently of `T`. This
   is the first assertion of DKV's Corollary. Step 6 at the place `v` then gives a compact open
   subgroup `K_v` of `G'(E_v)` such that the component `T_v` of every such member has a nonzero `K_v`-fixed vector. A pure tensor
   in `⊗'_p T_p` whose component at `v` is such a vector, combined with a nonzero vector of `T_∞`,
   is a nonzero vector of `T` fixed by `R'(ofPlace (.inr v) b)` for every `b ∈ K_v`. A
   one-dimensional member `ℂ χ` is fixed by the open kernel of `b ↦ χ(ofPlace (.inr v) b)`. By
   step 3 there is at most one such member, and `U` is the intersection of `K_v` with that
   kernel.

Together with the nonzero spherical vectors at the places `p ∉ Ω` (second hypothesis), uniform
levels at all the places of `Ω` give one open subgroup of `G'(𝔸_{E,f})` with nonzero fixed vectors
in every member. This is how the second assertion of DKV's Corollary follows. That assembly needs
nonzero fixed vectors in each member for commuting subgroups at different places, which the
restricted tensor product of step 1 provides; the finite-level vectors of a closed invariant
subspace of `L²([G'])` are dense in it (`Langlands.Global.mem_closure_finiteLevel`).

## Derived content and comparison with the sources

* The Lemma of DKV B.1.e (printed p. 80) concerns an arbitrary finite set `S` of places
  containing no archimedean place and two automorphic representations of `GL(m, D)` whose `L`- and
  `ε`-factors coincide outside `S`. Its Corollary (printed p. 81) keeps this `S`, assumes that
  `G_S` is a product of groups `GL(n, F_v)` and of multiplicative groups of division algebras,
  bounds the conductors at the places of `S` and, for a fixed `π^S`, gives a compact open
  `K ⊆ G_S` such that `π_S` has a nonzero `K`-invariant vector whenever `π^S ⊗ π_S` is
  automorphic. The ramification set of `D` (B.1.a, printed p. 78) is one admissible choice of
  `S`, not imposed by the Corollary. Here DKV's group `GL(m, D)` is `GL(1, A) = G'`, and `S` is
  the finite set `Ω` of finite places, with the hypothesis of the Corollary on the groups `G'(E_v)`,
  `v ∈ Ω`. The components outside `Ω` are prescribed through the Hecke characters `χ_p`
  (equivalent for irreducible representations, step 2) and the archimedean representation `σ`,
  in place of a fixed `π^S`. Only the factor at one place `v ∈ Ω` of such a level is retained
  (step 7).
* DKV's Lemma assumes that `S` contains no archimedean place (the remark after its proof, printed
  p. 81, says that this hypothesis can be removed). The statement prescribes the archimedean
  component through `σ`, so that two members agree at every place outside the set `Ω` of finite
  places, as the Lemma requires.
* DKV apply the global functional equation to automorphic representations in the cuspidal
  spectrum. The statement concerns all irreducible summands of `L²([G'])`. The one-dimensional
  summands, which are outside Godement–Jacquet's cuspidal space, are treated separately by weak
  approximation (step 3).
* DKV work in `L²(G(F) \ G(𝔸), ω)` with a unitary central character `ω`. The statement uses the
  Library's canonical `L²([G']) = L²(A_{G'} G'(E) \ G'(𝔸_E))`, the Hilbert sum of the spaces with
  fixed central character `ω` trivial on `A_{G'}`.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.a, printed p. 78: the setting and the ramification set. B.1.d, printed
  pp. 79–80: the conductor criterion for the subgroups `K_m` of `D^×`. B.1.e, printed pp. 80–81:
  the `L`- and `ε`-factors, the change-of-character formula, the Lemma comparing two
  automorphic representations that agree outside a finite set of finite places, and its
  Corollary.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Printed pp. 144 and 146: `𝒜_0(G, ω)` for division algebras. Theorem
  13.8 and Corollary 13.8, printed p. 179: the global functional equation.
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 5.7.1 (Flath),
  printed p. 152. Theorems 6.6.1 and 6.6.2, printed pp. 170–171. Definition 7.1.1 and
  Proposition 7.1.2, printed p. 184.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  Retained source `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`. Theorem 7.11, printed
  p. 234: the commutant of `S ⊗ I` for an irreducible set `S`.
* The local sources at split places (Godement–Jacquet's local theory, Jacquet–Piatetski-Shapiro–
  Shalika 1981 with Jacquet's 2012 correction, Casselman 1995, Bernstein–Zelevinsky 1977) are
  those listed on the page of `DivisionAlgebraHeckeClassFinitenessStatement`.
