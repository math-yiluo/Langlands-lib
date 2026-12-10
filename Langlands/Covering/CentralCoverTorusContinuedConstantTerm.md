# The continued constant term along `P` of torus Eisenstein series on coverings

The module `Langlands.Covering.CentralCoverTorusContinuedConstantTerm` states
`CoverTorusContinuedConstantTermStatement`: for split torus inducing data on a finite central
covering, the constant term along the unipotent radical of `P` of the continued Eisenstein series
is the sum, over representatives of the Weyl group, of the continued intertwining operators to
`P`, multiplied by the height characters of the conjugate parameters. The statement is not proved
in the module.

## The statement

`CoverTorusContinuedConstantTermStatement.{u, v}` takes the data of
`CoverTorusConstantTermCriterionStatement` (module
`Langlands.Covering.CentralCoverTorusIntertwiningSingularities`), in the same order, up to the
compact-finite section `φ ∈ coverCompactFiniteTorusSections …` for a split torus inducing
character `χ` on `H ≤ E`; they are listed on the page of
`Langlands.Covering.CentralCoverTorusConstantTermDetection`. Write `X = X^*(P) ⊗ ℂ`, `U` for the
unipotent radical `iU`, and `f_P` for the constant term along `P`
(`coverParabolicConstantTerm iU hU jU f`, defined in
`Langlands.Covering.CentralCoverTorusConstantTermDetection`).

The statement asserts that there are

- a morphism `π' : P → M` with `l ≫ π' = 𝟙 M`, and `IsIso (subgroupMultiplication l iU)`
  (`P = M ⋉ U`);
- a number `k` and, for `i < k`, points `w_i ∈ G(F)` and morphisms `c_i : M → M` with
  `IsWeylConjugation p l p l w_i c_i` (so `c_i` is the isomorphism `m ↦ w_i⁻¹ m w_i`);
- for each `i`, with `x_i = σ(w_i)`, the conjugate inducing data: `H_i = x_i H x_i⁻¹`, a
  character `χ_i` of `H_i` with `χ_i(x_i h x_i⁻¹) = χ(h)`, and
  `IsCoverTorusInducingCharacter π p l σ H_i χ_i`;

such that for every continuation `Ec` of the Eisenstein series of `φ` with domain of holomorphy
`Dc` (`IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
(eisensteinSeries hK π σ φ) Ec Dc`) and all continuations `Mc_i` of the intertwining operators
`M(w_i, λ)φ = intertwiningOperator hK hK π σ iU l iU jU c_i π' w_i φ λ` with domains of
holomorphy `DM_i`,

\[
  (E_c(\lambda))_P(x) = \sum_{i < k} m_P(\pi(x))^{w_i\lambda}\, M_{c,i}(\lambda)(x)
  \qquad (\lambda \in D_c \cap \textstyle\bigcap_i DM_i,\ x \in E),
\]

where `w_i λ = weylParameter l c_i π' λ` and `m_P(g)^μ = hK.heightPower μ g`.

The Library's `intertwiningOperator` includes the height factor `m_P(π(x))^{-w λ}` of the target
parabolic subgroup (here `P` itself, with the same compact subgroup `K`), so
`m_P(π(x))^{w_i λ} M(w_i, λ)φ(x)` is the intertwining integral
`∫ φ_λ(σ(w_i)⁻¹ ι_U(u) x) du` over `(U(F) ∩ w_i U(𝔸) w_i⁻¹) \ U(𝔸)`, the term of II.1.7 (i)
below.

The data `(π', w_i, c_i, H_i, χ_i)` are those that `CoverTorusIntertwiningContinuationOn`
quantifies over for the target parabolic subgroup `Q = P`, with `V = U`, `ι_V = ι_U` and the
same compact subgroup. The statement holds for every continuation: their values on the domains
of holomorphy are those of the unique meromorphic continuations.

## Mathematical origin

C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (Cambridge
Tracts in Mathematics 113, 1995):

- **II.1.7, Proposition (i) (printed p.92; the section begins on p.91).** Let `(M, 𝔓)` be a
  cuspidal datum, `π ∈ 𝔓` in the domain of convergence, `φ_π` a section and `P' = M'U'` a
  standard parabolic subgroup with `M'` conjugate to `M`. Then the constant term of
  `E(φ_π, π)` along `P'` is the sum of the `M(w, π)φ_π` over the `w ∈ W(M)` with
  `w M w⁻¹ = M'`. The proof uses the Bruhat decomposition `G(F) = ⊔ P(F) w⁻¹ P'(F)`.
- **IV.1.9, Proposition (c)(iii) (printed p.140).** The constant terms along standard parabolic
  subgroups of the continued Eisenstein series are given by the formula of II.1.7, as an
  equality of meromorphic functions; the intertwining operators are continued by IV.1.8 (b)
  (printed p.140).

Here `M` is a split torus and `P = P' = P_0` is minimal: `W(M)` is the whole Weyl group of `M`,
every `w ∈ W(M)` satisfies `w M w⁻¹ = M`, and `P` is the only standard parabolic subgroup whose
Levi subgroup is conjugate to `M`. The `w_i` are representatives in `G(F)` of the Weyl group
`N_G(M)(F) / M(F)`. MW's operator `M(w, π)φ_π(g)` is the integral of `φ_π(w⁻¹ u g)` over
`(U ∩ wUw⁻¹)(𝔸) \ U(𝔸)`; because `φ_λ` is left invariant under the lift of `U(𝔸)`, it equals
the integral over `(U(F) ∩ wU(𝔸)w⁻¹) \ U(𝔸)` with the Library's normalization
`vol(U(F) \ U(𝔸)) = 1`. In the domain of convergence the Library proves the constant-term formula
on coverings in the general form of Bernstein–Lapid (6.17): `coverEisensteinConstantTerm`
(module `Langlands.Covering.CentralCoverEisensteinConstantTerm`), with supplied Bruhat
representatives and geometric-lemma data. When `M = G` the Weyl group is trivial, `U` is
trivial, and the formula says that the continuation is `m_P^λ` times the continuation of
`M(1, λ)φ = φ`.

On a finite central covering the conjugate data must be inducing data again: conjugation by
`x_i` preserves the inverse image of `M(𝔸)`, the central kernel of `π` and the lift of `M(F)`,
so `x_i H x_i⁻¹` is maximal abelian in that inverse image and `χ_i` is continuous, trivial on the
lift of `M(F)` and injective on the kernel. These properties are part of the statement.
