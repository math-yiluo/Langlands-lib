# Pseudo-Eisenstein packets of a cuspidal datum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumPacket` works in the namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It constructs the closed subspace of canonical
`L²([GL_{r+1}])` spanned by the pseudo-Eisenstein packets of one cuspidal datum. It proves no
property of this subspace.

## Definitions

Let `F : Type` be a number field, `d : Fin k → ℕ` and `hd : ∑ j, (d j + 1) = n`.

- `cuspidalDatumShape d hd` is the standard block shape of `GL_n` with `k` blocks of sizes
  `d j + 1`, in this order. Its parabolic is the standard upper block parabolic `P = M U`
  with Levi `M = ∏_j GL_{d j + 1}`.
- `IsCuspidalDatumSection d hd S φ`, for cuspidal realizations `S j` of `GL_{d j + 1}`
  (`CuspidalOperatorRealization F (d j)`) and `φ : GL_n(𝔸) → ℂ`, is the conjunction of:
  1. smoothness of `φ` in the archimedean variable (`ArchimedeanGL.smoothFunctions`) for every
     finite adelic point;
  2. right invariance under an open subgroup of `GL_n(𝔸_f)`;
  3. right `K`-finiteness for the standard maximal compact subgroup `K = standardCompact F n`:
     the right `K`-translates of `φ` span a finite-dimensional space;
  4. left invariance under `U(𝔸)`;
  5. for every `κ ∈ K`, the function `m ↦ δ_P(m)^{-1/2} φ(m κ)` on `M(𝔸)`
     (`leviHalfCharacter`) is a finite linear combination of the products
     `m ↦ ∏_j f_j(m_j)` with `f_j` a form of `S j`.

  This is the condition of the Library's `CuspidalPairEisenstein.IsSection` for two blocks,
  extended to `k` blocks and with the realizations `S j` themselves on all blocks. In the
  compact picture such `φ` are the `K`-finite vectors of the representation of `GL_n(𝔸)`
  induced from the tensor product of the `S j`, with normalized induction.
- `cuspidalDatumHeight d hd g : Fin k → ℝ`. Choose a factorization `g = p κ` with `p ∈ P(𝔸)`
  and `κ ∈ K` (`exists_isStandardIwasawaFactorization`). The `j`-th coordinate is
  `log |det m_j(p)|_𝔸`, for the `j`-th diagonal block `m_j(p)` and the idelic norm
  (`blockDeterminantNorm`). The definition uses one chosen factorization. Two factorizations
  differ by an element of the compact group `P(𝔸) ∩ K`, on which the continuous positive
  characters `blockDeterminantNorm` are trivial. This independence is not proved here.
- `cuspidalDatumCentreProjection d x = x − ((∑_j x_j) / (∑_j (d j + 1))) · (d j + 1)_j` is the
  projection along the central direction `(d j + 1)_j` onto the hyperplane of coordinate sum
  zero. A central element `z` of `GL_n(𝔸)` translates the height by `log|z|_𝔸 · (d j + 1)_j`,
  so a function of the projected height is invariant under the centre.
- `cuspidalDatumPacket d hd φ h₀ g` is the sum over `γ ∈ P(F) \ GL_n(F)` (as `tsum` over the
  right cosets, at chosen representatives) of `h₀(proj H(γ g)) · φ(γ g)`. Each term is
  independent of the representative when `φ` is a section, since `φ` and the height are left
  invariant under `P(F)` (product formula). This is not proved here.
- `cuspidalDatumPacketSpace F r d hd S`, for `n = r + 1`, is the closure of the span of the
  classes `y` in canonical `L²([GL_{r+1}])` with the following property. There are a section
  `φ` of the datum, a smooth compactly supported `h₀ : ℝ^k → ℂ` and a continuous
  rational-invariant function `f` on `GL_{r+1}(𝔸)` equal to the packet of `φ` and `h₀` at
  every point, such that `y` is the class of `f` (`IsCanonicalGeneralLinearFormClass`).

## Behaviour under the positive split centre

Canonical `L²([GL_{r+1}])` is `L²` of the quotient of `GL_{r+1}(F) \ GL_{r+1}(𝔸)` by the positive
split centre `A_G`: the scalars `a` with archimedean components one common positive real number
and finite components `1` (as in `CuspidalPairPoles.IsPositiveArchimedeanScalar`).
`IsCanonicalGeneralLinearFormClass F r y f` requires the continuous function `f` to be pulled
back from that quotient. Hence a packet contributes a generator of the space only if it is
invariant under `A_G`.

For `a ∈ A_G` the half modulus is `1` and the height moves by a multiple of `(d j + 1)_j`, so the
profile factor `h₀(proj H(g))` is invariant. In each block, `a` acts as the corresponding
positive scalar of `GL_{d j + 1}(𝔸)`. If every `S j` is trivial on the positive split centre of
its block (`CuspidalPairPoles.IsTrivialOnSplitCentre`), every section, and with it every term of
the packet, is invariant under `A_G`. If the irreducible `S j` have central characters `ω_j`,
a section and its packet transform under the centre of `GL_{r+1}(𝔸)` by `∏_j ω_j`, so a nonzero
packet is `A_G`-invariant only when `∏_j ω_j` is trivial on `A_G`. When this product is
nontrivial on `A_G` the space is zero. For example, for `GL_1` with one block and the cusp line
of the unitary character `|·|_𝔸^{i}`, every packet is a multiple of that character, which is not
`A_G`-invariant, and the space is `0`. These consequences are not proved here.

The definition assumes neither unitarity of the `S j` nor the normalization `(1)` of
Mœglin–Waldspurger §II.1. Replacing each `S j` by its twist by `|det|^{s_j}` with
`∑_j (d j + 1) s_j = 0` multiplies each section by `exp ⟨s, H(g)⟩`, and `⟨s, H⟩ = ⟨s, proj H⟩`.
The twist thus changes only the profile, by a smooth factor, and leaves the space unchanged
(not proved here).

## Relation to the literature

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (`moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`), fix in the
Introduction, p. 605, a unitary character `ξ` of `𝔸^× / F^×` and work in the space `L²_ξ` of
functions transforming under the centre `Z_G(𝔸)` by `ξ` and square integrable modulo the centre.
In §II.1, pp. 643–645 (PDF pp. 40–42), they consider pairs `(M, V)` with
`M = GL(N_1) × ⋯ × GL(N_m)` standard and `V = V_1 ⊗ ⋯ ⊗ V_m` an irreducible space of cuspidal
forms, under three hypotheses: the representation `ρ` on `V` is unitary, the restriction of its
central character to `Z_G(𝔸)` is `ξ`, and `(1)`: if `N_i = N_j` and `ρ_i ≅ ρ_j[s]` for some
complex `s`, then `V_i = V_j`. They use the space `P(ρ)` of `K`-finite holomorphic functions of
Paley–Wiener type `φ : X(M) → I(ρ)`, a map `A : P(ρ) → L²` defined by the pseudo-Eisenstein
series (the sum over `P(F) \ G(F)` of the inverse Fourier transform of `φ`), and the inner
product formula of p. 645 (from Langlands, lemma 4.6 (ii)).

The space defined here is the comparison object for one fixed ordered tuple `(d, S)`, under the
conditions of the previous section. When `∏_j ω_j` is trivial on `A_G`, so that `ξ = ∏_j ω_j`
restricted to `Z_G(𝔸)` is trivial on `A_G`, `L²_ξ` is a closed subspace of canonical
`L²([GL_{r+1}])`.
By the Paley–Wiener theorem, the inverse Fourier transforms of the `φ ∈ P(ρ)` are the finite
sums of products of a section with a smooth compactly supported function of the height modulo
the centre. These are the packets above, so the space is the closure of the image of the single
map `A` of this tuple. A unitary `ξ` that is nontrivial on `A_G` agrees on `A_G` with
`|det|^{iτ}` for a real `τ`. Multiplication by the unitary character `|det|^{-iτ}` maps `L²_ξ`
isometrically onto the space of a central character trivial on `A_G` and twists every block
of the data by `|det|^{-iτ}`. The packets of a datum with compactly supported profile are
locally finite sums. Hence they are continuous and left `GL_n(F)`-invariant, and when `A_G`-invariant they are
square integrable on the quotient. All these identifications are explanatory and not proved
here. Without them the space has fewer generators.

Mœglin and Waldspurger fix a conjugacy class `𝔛` of pairs `(M, V)` (p. 643), and their space
`L²_𝔛` is the completion of the images of the maps `A` as `(M, V)` runs over `𝔛` (p. 645). It is
the part of the decomposition of `L²` along cuspidal data (Introduction, p. 605, after Langlands,
p. 95, and Arthur, lemme 6) for the equivalence class containing `𝔛`. The space defined here
uses one ordered tuple only. For a datum as in §II.1 it lies in that class-wide space (not
proved here). The module claims
neither equality with the class-wide space, nor its decomposition (§II.3, p. 649, Théorème II.3
and the Corollaire), nor the fact that a noncuspidal irreducible summand is not orthogonal to
the space of some datum with `k > 1` blocks.
