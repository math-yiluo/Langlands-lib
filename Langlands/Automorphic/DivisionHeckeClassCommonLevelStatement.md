# A common level for the Hecke class of a cuspidal representation on a division algebra

Module `Langlands.Automorphic.DivisionHeckeClassCommonLevelStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionHeckeClassCommonLevelStatement`, and contains no proof.

In words: let `π` be a cuspidal automorphic representation of `GL_n` over a number field `E`,
`n = r + 1`, let `A` be a central division algebra of dimension `n²` over `E` with unit group
`G' = Aˣ`, and fix a finite set `Ω` of finite places and identifications `E_v ⊗ A ≅ M_n(E_v)` at
the finite places `v ∉ Ω` and at infinity. There is one open subgroup `L` of `G'(𝔸_{E,f})` such
that every irreducible closed invariant subspace of `L²([G'])` in the Hecke class of `π` off `Ω`
contains a nonzero `L`-fixed vector. This is the bound on the conductors of the members of the
Hecke class in the proof of the Corollary of Deligne–Kazhdan–Vignéras (DKV), B.1.e.

## Library notation

The notation is that of the module `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`,
which this module imports and whose Markdown describes it in detail.

* `G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` is the unit group scheme of `A`,
  with `hG' : IsConnectedReductive G'`. `L²([G'])` is
  `Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')`, and
  `R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'` is the
  right regular representation of `G'(𝔸_E)` on it.
* `FiniteAdelicGroupPoints E G'` is `G'(𝔸_{E,f})`, and `AdelicGroupPoints.ofFinite E G'` includes
  it into `G'(𝔸_E)` with archimedean component `1`.
* `S : CuspidalOperatorRealization E r` is a cuspidal realization of `GL_n`, with
  `CuspidalPairPoles.IsTrivialOnSplitCentre S`; `π` is the cuspidal automorphic representation it
  realizes and `V_S = cuspidalRealizationClosure E r S`.
* `IsInHeckeClass hG' S Ω s sInf T` says two things. First, at each finite place `p ∉ Ω` there
  is one character `χ` of the spherical Hecke algebra of `GL_n(E_p)` with
  `HasSphericalHeckeCharacterOn` on both sides: `T` contains a nonzero smooth vector fixed by
  `GL_n(𝒪_p)` (acting through the chart `s p hp`), and every element `h` of the spherical Hecke
  algebra acts on every such fixed vector of `T` as multiplication by `χ h`; likewise the space of
  `S` contains a nonzero `GL_n(𝒪_p)`-fixed vector, and `h` acts on every `GL_n(𝒪_p)`-fixed vector
  of that space as multiplication by `χ h`. Second, some irreducible closed
  `GL_n(E_∞)`-invariant `W ≤ V_S` has an isometric embedding into `T` intertwining the actions
  of `GL_n(E_∞)`, through the chart `sInf` on the side of `G'`.
* `Langlands.Analysis.IsIrreducibleSubrepresentation ρ V` says that `V` is a nonzero closed
  `ρ`-invariant subspace whose only closed `ρ`-invariant subspaces are `0` and `V`.

## The statement

`DivisionHeckeClassCommonLevelStatement` is the following proposition. Let

* `E` be a number field with `[CompactSpace (AdeleQuotient E)]`, `r : ℕ`;
* `S : CuspidalOperatorRealization E r` with `IsTrivialOnSplitCentre S`;
* `A` an `E`-algebra (`[Ring A] [Algebra E A] [FiniteDimensional E A]`) with
  `Algebra.IsCentral E A`, `Module.finrank E A = (r + 1) ^ 2` and `∀ a : A, a ≠ 0 → IsUnit a`;
* `hG' : IsConnectedReductive G'`;
* `Ω : Finset (Langlands.Global.FinitePlace E)` such that at every `v ∈ Ω` the algebra
  `E_v ⊗[E] A` is a division algebra or is isomorphic to `M_n(E_v)` as an `E_v`-algebra;
* `s` a family of `E_p`-algebra isomorphisms `E_p ⊗[E] A ≃ M_n(E_p)` for the finite places
  `p ∉ Ω`, and `sInf` an `E_∞`-algebra isomorphism `E_∞ ⊗[E] A ≃ M_n(E_∞)`.

Then there is `L : Subgroup (FiniteAdelicGroupPoints E G')` with `IsOpen (L : Set _)` such that
for every `T : Submodule ℂ L²([G'])` with `IsIrreducibleSubrepresentation R' T` and
`IsInHeckeClass hG' S Ω s sInf T` there is `x ∈ T`, `x ≠ 0`, with
`R' (AdelicGroupPoints.ofFinite E G' b) x = x` for all `b ∈ L`.

The hypotheses are those of `DivisionAlgebraHeckeClassFinitenessStatement`, without the Hilbert
sum decomposition: the statement is about all irreducible closed invariant subspaces in the Hecke
class.

## Why the statement is true

This is steps 1–7 of the argument in the Markdown of `DivisionAlgebraHeckeClassFinitenessStatement`.
Fix a nontrivial additive character `ψ = ⊗_v ψ_v` of `𝔸_E / E`. Let `T` be in the Hecke class,
and write `σ_∞ = π_∞ ∘ infiniteChart sInf` for the archimedean component of `π` transported to
`G'(E_∞)`.

1. **Factorization.** `T` is an irreducible unitary representation of `G'(𝔸_E)`. Since `A` is a
   division algebra, `[G']` is compact (the Library states this as
   `Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement`), so `T` is admissible and
   factors as a restricted tensor product `⊗'_v T_v` of irreducible unitary representations.
2. **Components outside `Ω`.** At infinity, `V_S ≅ π_∞ ⊗̂ π_f` is `π_∞`-isotypic for
   `GL_n(E_∞)`, and `T` is `T_∞`-isotypic for `G'(E_∞)`. The irreducible `W ≤ V_S` that embeds
   into `T` therefore gives `T_∞ ≅ σ_∞`. Take a finite place `p ∉ Ω`. Through the chart `s_p`,
   `T_p` has nonzero vectors fixed by `GL_n(𝒪_p)`, and the spherical Hecke algebra acts on them by
   the character `χ_p` of the unramified component `π_p`. An irreducible unramified
   representation is determined by its Hecke character (Getz–Hahn, Proposition 7.1.2), so
   `T_p ≅ π_p ∘ localChart p s_p`. Hence all members of the Hecke class have isomorphic
   components at every place outside `Ω`, infinite places included.
3. **The case `n = 1`.** Then `A ≅ E`, `G' ≅ GL_1`, and `T` is a line spanned by a unitary
   character `ω` of `𝔸_E^× / E^× A_{G'}`. For two members `ω`, `ω'` of the Hecke class, the ratio
   `ω' ω⁻¹` is trivial on the subgroup of ideles away from `Ω` by step 2 and density of
   finite-support tuples. It is also trivial on the diagonal `E^×`, whose projection to
   `∏_{v ∈ Ω} E_v^×` is dense by weak approximation. Thus all members are the same line `ℂ ω`.
   The restriction of the continuous unitary character `ω` to `G'(𝔸_{E,f})` has an open kernel
   (the image of a small compact open subgroup is a compact subgroup of the circle near `1`,
   hence trivial), and this kernel is a common level. From now on `n ≥ 2`.
4. **Members are cuspidal in the sense of Godement–Jacquet.** For a division algebra (matrix
   size `m = 1`), Godement–Jacquet define the cuspidal space `𝒜_0(G, ω)` as the automorphic forms
   orthogonal to the reduced-norm characters `g ↦ ω_1(ν(g))` with `ω_1^n = ω` (printed pp. 144
   and 146). For `ω = ω_T`, the central character of `T`, each character line lies in `L²([G'])`
   because `A_{G'}` is connected and `ω_T` is trivial there. If the orthogonal projection from
   `T` onto such a line is nonzero, it is injective because its kernel is closed and invariant.
   This would give `dim T = 1`. But the cuspidal `π` is generic (Shalika, as cited in DKV B.1.c,
   printed p. 79). Its archimedean component has a Whittaker functional transforming by a
   nontrivial character of the upper unipotent subgroup. That subgroup lies in the commutator
   subgroup for `n ≥ 2`, so `σ_∞ ≅ T_∞` has dimension greater than one. Consequently all the
   automorphic forms in `T` lie in `𝒜_0(G', ω_T)`.
5. **Comparison by the functional equation.** Godement–Jacquet Corollary 13.8 (printed p. 179)
   gives the global functional equation for both `T` and `π`. Write
   `γ(s, τ, ψ_v) = ε(s, τ, ψ_v) L(1 − s, τ̃) / L(s, τ)` for the ratio from the local functional
   equation (Theorem 3.3, printed pp. 30–34). The matching components from step 2 give the same
   factors off `Ω`, including the factors of the contragredients. DKV B.1.e compare in this way
   two representations of one group; the comparison only involves the local factors, so it
   applies equally to `T` on `G'` and `π` on `GL_n`. Dividing one global equation by the other
   gives
   `∏_{v ∈ Ω} γ(s, T_v, ψ_v) = ∏_{v ∈ Ω} γ(s, π_v, ψ_v)`.

   Write `X_v = q_v^{−s}` and `ε(s, T_v, ψ_v) = c_v X_v^{m_v(T)}`. If
   `L(s, T̃_v) = 1 / P_{T̃_v}(X_v)` with `P_{T̃_v}(0) = 1`, put `d_v(T) = deg P_{T̃_v}`. The order of
   the local `γ`-factor at `X_v = 0` is `m_v(T) + d_v(T)`: the numerator polynomial
   `1 / L(s, T_v)` has constant term one and the denominator `P_{T̃_v}(q_v⁻¹ X_v⁻¹)` has order
   `−d_v(T)`. For the rational prime `ℓ` below `v`, write `q_v = ℓ^{f_v}`. The functions
   `s ↦ ℓ^{−s}` are algebraically independent for distinct primes, since distinct prime monomials
   give exponentials with distinct exponents. In the product equality, take the order at
   `ℓ^{−s} = 0` for each prime. This gives
   `∑_{v ∈ Ω, v | ℓ} f_v (m_v(T) + d_v(T)) = ∑_{v ∈ Ω, v | ℓ} f_v (m_v(π) + d_v(π))`.
6. **Local conductor and level bounds.** For an irreducible local representation `τ` at `v`,
   let `a(τ)` be the exponent of `q_v^{−s}` in `ε(s, τ, ψ_v⁰)` for an additive character `ψ_v⁰`
   of conductor zero, trivial on `𝒪_v` and nontrivial on `𝔭_v⁻¹`. If `ψ_v(x) = ψ_v⁰(b_v x)`, the
   change-of-character formula in DKV B.1.e (printed p. 80) gives `m_v(T) = a(T_v) + n ord_v(b_v)`.

   At a division place the lemma of DKV B.1.d gives `a(τ) ≥ n − 1`. The groups
   `K_{n−1} = 𝒪_D^×` and `K_m = 1 + 𝔓_D^{m − n + 1}` for `m ≥ n` have the property that `τ` has a
   nonzero `K_m`-fixed vector when `m ≥ a(τ)`.

   At a split place, write `F = E_v` and `X = q_v^{−s}`. An arbitrary irreducible admissible `τ`
   embeds in the normalized parabolic induction `J` of a tensor product of supercuspidal `ρ_j` of
   `GL_{n_j}(F)` from a standard block parabolic (Casselman, Theorem 5.1.2). Godement–Jacquet
   Theorem 3.4 gives multiplicativity of the `ε`-factor for `J`. By the subquotient calculation
   in §3, printed p. 34, `γ(s, τ, ψ_v⁰) = γ(s, J, ψ_v⁰)`, and the ratios `L(s, τ)/L(s, J)` and
   `L(s, τ̃)/L(s, J̃)` are polynomials in `X` with constant term one. If `Q(X)` is the latter
   polynomial, comparing orders at `X = 0` gives `a(τ) = ∑_j a(ρ_j) + deg Q`.

   Each `ρ_j` is generic (Bernstein–Zelevinsky, §§3.5 and 4.4). The newform theorem of
   Jacquet–Piatetski-Shapiro–Shalika (§5.1, with Jacquet's 2012 correction) gives `a(ρ_j) ≥ 0` and
   a nonzero fixed vector under the newform subgroup at that exponent. For `n_j = 1` this is the
   character conductor criterion in §1.1. In particular `a(τ) ≥ 0`. Let `K_d(M)` be the kernel of
   reduction modulo `𝔭_v^M` on `GL_d(𝒪_v)`. For `M ≥ max(1, a(τ))`, each `K_{n_j}(M)` lies in the
   corresponding newform subgroup of `ρ_j`. The subgroup `K_n(M)` has an Iwahori factorization for
   the parabolic by block elimination and meets its block diagonal Levi in `∏_j K_{n_j}(M)`.
   Casselman Proposition 3.3.6 now gives a nonzero `K_n(M)`-fixed vector in the subrepresentation
   `τ` of `J`. This bound holds for every irreducible admissible `τ` of `GL_n(F)`.
7. **A common level.** Step 6 bounds every `m_v(T)` below, and each `d_v(T)` is nonnegative.
   Since `f_v > 0`, the weighted sums in step 5 bound each `m_v(T)` above, by a bound that depends
   only on `π`, `ψ` and `Ω`. The same holds for `a(T_v)` by the fixed change-of-character shift.
   Thus the subgroups of step 6 give a single compact open subgroup `K_Ω` of `∏_{v ∈ Ω} G'(E_v)`
   under which every member has a nonzero fixed vector.

   At all places outside a finite set `Ω'` containing `Ω`, use reference isomorphisms
   `r_p : E_p ⊗[E] A ≃ M_n(E_p)` for which the defining compact subgroups of the restricted
   product are `K'_p = r_p⁻¹(GL_n(𝒪_p))`. By Skolem–Noether, `s_p = Ad(g_p) ∘ r_p` for some
   `g_p ∈ GL_n(E_p)`, so `T_p ∘ r_p⁻¹ ≅ T_p ∘ s_p⁻¹ ≅ π_p` is unramified and `T_p` has nonzero
   `K'_p`-fixed vectors. At the finitely many `p ∈ Ω' ∖ Ω`, `T_p` has nonzero vectors fixed by
   `s_p⁻¹(GL_n(𝒪_p))`. The restricted tensor product gives a nonzero fixed vector in every member
   for the compact open subgroup
   `L = K_Ω × ∏_{p ∈ Ω' ∖ Ω} s_p⁻¹(GL_n(𝒪_p)) × ∏_{p ∉ Ω'} K'_p` of `G'(𝔸_{E,f})`, which depends
   only on `π`, `ψ`, `Ω`, `s` and the reference isomorphisms.

## Comparison with the source

DKV B.1.e (printed p. 80) compare the global functional equations of two automorphic
representations of one fixed group `G = GL(m, D)` whose factors agree away from `S`. Their
Corollary (printed p. 81) bounds the conductors of the components at `S` and supplies a compact
open subgroup of the product over `S` fixing a nonzero vector; the finiteness then follows by
Appendix 2. In the statement, the representations compared live on two different inner forms,
`G'` and `GL_n`. That comparison is not in DKV: here the matching factors away from `Ω` (step 2)
permit a comparison between `G'` and `GL_n` through the Godement–Jacquet functional equations
(Corollary 13.8), as in step 5, and DKV's order argument is then applied to it. The statement
also chooses the level in the whole group `G'(𝔸_{E,f})`, using the unramified components at the
places outside `Ω` (step 7), where DKV fix the data outside `S`. The split places in `Ω` are
handled by the principal congruence bound of step 6, derived from the local theory of
Godement–Jacquet, the newform theorem for supercuspidal representations and Casselman's lifting
of fixed vectors, in place of the newform subgroups of generic representations invoked in DKV
B.1.d. The Markdown of `DivisionAlgebraHeckeClassFinitenessStatement` compares the Hecke class
with the setting of DKV.

## Use

The statement supplies the level for the multiplicity count in the proof of
`DivisionAlgebraHeckeClassFinitenessStatement`. At the common level `L`, each member of the Hecke
class that occurs in a Hilbert sum contributes a copy of the common archimedean constituent
`σ_∞` to the `L`-fixed part `L²([G'])^L`. Since that constituent has finite multiplicity in the
fixed part, only finitely many summands of the Hilbert sum can be in the Hecke class.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.c, printed p. 79, cites Shalika for genericity in the cuspidal spectrum of
  `GL_n`. The lemma in B.1.d, printed pp. 79–80, gives the conductor criterion for the subgroups
  `K_m` of `D^×`. B.1.e, printed pp. 80–81, compares the global functional equations and gives the
  change-of-character formula.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics 260,
  Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF page −
  10). Theorem 3.3, printed pp. 30–31, gives the nonarchimedean factors. Printed p. 34 gives the
  polynomial ratios and the equality of `γ`-factors for an irreducible subquotient. Theorem 3.4,
  printed p. 36, gives multiplicativity for parabolic induction. Printed pp. 144 and 146 define
  `𝒜_0(G, ω)` and identify it for division algebras. Theorem 13.8 and Corollary 13.8, printed
  p. 179, give the global functional equation for irreducible representations in that space.
* I. N. Bernstein, A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*, Ann.
  Sci. Éc. Norm. Supér. 10 (1977), 441–472. Retained source `bernstein-zelevinsky-1977-induced-i`,
  SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`. Sections 3.5 and 4.4,
  printed pp. 452 and 454: the top derivative is the Whittaker quotient, and it is nonzero for
  irreducible supercuspidals.
* H. Jacquet, I. I. Piatetski-Shapiro, J. Shalika, *Conducteur des représentations du groupe
  linéaire*, Math. Ann. 256 (1981), 199–214. Retained source `jpss-1981-conductor`, SHA-256
  `986b06d6c16221fd55f04480604a1b17bf11004a704ab16b78acdd131ae6d49d`. Section 1.1, printed p. 199,
  specifies the conductor-zero additive character and the rank-one case. Section 5.1, printed
  p. 211, gives the newform criterion for generic irreducibles.
* H. Jacquet, *A correction to Conducteur des représentations du groupe linéaire*, Pacific J.
  Math. 260 (2012), 515–525. Retained source `jacquet-2012-conductor-correction`, SHA-256
  `98f02c2aef04bff162c1ceb0a42dd122da746d1304a90d82366a848f22713adf`. Theorem 1, printed p. 517:
  the corrected proof of the existence of essential vectors.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1 May 1995. Retained source `casselman-1995-admissible-representations`,
  SHA-256 `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`. Theorem 5.1.2,
  printed p. 46: embedding into a supercuspidally induced representation. Proposition 3.3.6,
  printed p. 36: fixed vectors in a nonzero subrepresentation of a parabolic induction.
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Definition 7.1.1 and
  Proposition 7.1.2, printed p. 184: an unramified representation is determined by its Hecke
  character.
