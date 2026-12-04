# Statement: transfer factors of cyclic automorphic induction on a block Levi subgroup

Module `Langlands.BaseChange.CyclicInductionLeviTransferFactorStatement`. It states
`CyclicInductionLeviTransferFactorStatement.{u, v}` and does not prove it.

## Source

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew.
Math. 645 (2010), 3.6, printed pp. 57–58 (PDF pp. 17–18; source ID
`henniart-lemaire-2010-formules-caracteres-induction-automorphe`). There the authors make
precise Lemma 1 of Henniart–Herb, *Automorphic induction for GL(n)*, Duke Math. J. 78 (1995),
§4.6, printed p. 150 (source ID `henniart-herb-1995-induction`), whose proof Henniart–Herb
leave to the reader: for `γ = (γ₁, …, γ_t)` in the Levi subgroup `L_H` of `H`, regular in `G`,
the transfer factor `Δ(γ) = κ(e Δ̃(γ))` of `G` and `H` and the product
`Δ_L(γ) = ∏_i Δ_i(γ_i)` of the transfer factors of the blocks satisfy
`Δ(γ) = κ(h ε) Δ_L(γ)` when `e = h e₁ ⋯ e_t` with `h ∈ F^×`.

The Library's `inductionTransferFactor` is the full transfer factor `Δ^H_G = Δ^{H,1}_G Δ^{H,2}_G`
of Henniart–Herb 3.3. Its second factor `inductionTransferFactorTwo`, `κ(e₀ Δ̃(γ))`, is the
factor that Henniart–Lemaire compare. Its first factor `inductionTransferFactorOne`,
`|D_G(γ)|_F^{1/2} |D_H(γ)|_E^{-1/2}`, is not multiplicative over the blocks: its quotient by the
product of the block factors is a quotient of relative discriminants. The statement includes
these discriminants, so it compares full transfer factors.

## The statement

Let `F` (universe `u`) and `E` (universe `v`) be nonarchimedean local fields, `E` a finite
extension of `F` with its module topology, and `σ₀` an `F`-automorphism of `E` of order `d`
with fixed field `F` (`IsCyclicAlgebra σ₀ d`). Let `κ` be a character of `F^×` with kernel the
norm subgroup `N_{E/F}(E^×)` and `b` a basis of `E` over `F`, which defines the embedding
`restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`. Let `B = (m₁, …, m_r)` be a block shape of
`m`, and let `e₁, …, e_r` be nonzero elements of `E` with `σ₀ e_a = (-1)^{m_a(d-1)} e_a`. Let
`h ∈ F^×` and `e₀ = h e₁ ⋯ e_r`. Let `γ = (γ₁, …, γ_r)` be an element of the block Levi subgroup
`M_H = ∏_a GL_{m_a}(E)` (`B.Levi E`) whose image in `GL_{md}(F)` under `restrictionEmbedding`
of `B.leviEmbedding E γ` is regular semisimple. Then

`Δ_{e₀}(γ) · |N_{E/F} D_{H/M_H}(γ)|_F^{1/2} = κ(h ε) · ∏_a Δ_{e_a}(γ_a) · |D_{G/M_G}(γ)|_F^{1/2}`,

where:

- `Δ_{e}` is `inductionTransferFactor b κ σ₀ e`, on `GL_m(E)` on the left (at
  `B.leviEmbedding E γ`) and on `GL_{m_a}(E)` on the right;
- `D_{H/M_H}(γ)` is `relativeParabolicDiscriminant B E γ`, the determinant of
  `1 - Ad(γ)⁻¹` on `𝔤𝔩_m(E)/𝔪_H`, and `|x|_F` is `LocalField.residueNormalizedAbsoluteValue F`;
- `M_G = ∏_a GL_{m_a d}(F)` is the block Levi subgroup of the block shape
  `scaledBlockShape B d`, and `D_{G/M_G}(γ)` is its `relativeParabolicDiscriminant` at the
  blockwise image `(restrictionEmbedding b m_a γ_a)_a`;
- `ε = inductionBlockSign F B d = (-1)^{(Σ_{a<b} m_a m_b) d(d-1)/2}`.

The hypothesis `σ₀ e₀ = (-1)^{m(d-1)} e₀` of Henniart–Herb 3.2 is not assumed: it follows from
the hypotheses on the `e_a`, since `σ₀ h = h` and `Σ_a m_a = m`.

## Why the statement holds

The two factors of `Δ` are compared separately; neither comparison is carried out in this file.

*The positive factor.* The Weyl discriminant of a block diagonal element with regular
semisimple blocks is the product of the Weyl discriminants of its blocks and of the relative
discriminant of the Levi subgroup (the Library's `weylDiscriminant_leviEmbedding`); this applies
on `GL_m(E)` to `γ` and on `GL_{md}(F)` to its image, whose blocks are regular semisimple
because the image is. The matrix of `restrictionEmbedding b m` at a block diagonal element is block
diagonal for the shape `scaledBlockShape B d` with the blocks `restrictionEmbedding b m_a γ_a`,
because `finProdFinEquiv` lists the `d` coordinates of each row of `E^m` consecutively. So
`D_G(γ) = ∏_a D_{G_a}(γ_a) · D_{G/M_G}(γ)` and `D_H(γ) = ∏_a D_{H_a}(γ_a) · D_{H/M_H}(γ)`, and the
positive factors satisfy
`Δ^{1}(γ) · |D_{H/M_H}(γ)|_E^{1/2} = ∏_a Δ^{1}_a(γ_a) · |D_{G/M_G}(γ)|_F^{1/2}`; all these
discriminants are nonzero because the image of `γ` is regular.

*The factor `κ(e₀ Δ̃(γ))`.* This is Henniart–Lemaire's computation. With `r(·, ·)` the resultant
of characteristic polynomials (`charpolyResultant`), multiplicativity of the resultant gives
`r(γ, δ) = ∏_{a,b} r(γ_a, δ_b)` for block diagonal `γ, δ`, hence
`Δ̃(γ) = ∏_{a,b} ∏_{i<j} r(σ^i γ_a, σ^j γ_b) = c ∏_a Δ̃(γ_a)` with
`c = ∏_{a≠b} ∏_{i<j} r(σ^i γ_a, σ^j γ_b)`. Exchanging the arguments of a resultant of degrees
`m_a, m_b` costs `(-1)^{m_a m_b}`, so `c = ε ∏_{a<b} ∏_{i≠j} r(σ^i γ_a, σ^j γ_b)`. For `a < b`,
`∏_{i,j} r(σ^i γ_a, σ^j γ_b) = N_{E/F}(∏_k r(γ_a, σ^k γ_b))` and
`∏_i r(σ^i γ_a, σ^i γ_b) = N_{E/F}(r(γ_a, γ_b))`, and these resultants are nonzero because the
image of `γ` is regular, so the remaining product is a norm from `E^×` and lies in the kernel
of `κ`. Since `e₀ = h ∏_a e_a` and each `e_a Δ̃(γ_a)` lies in `F^×` (Henniart–Herb 3.2),
`κ(e₀ Δ̃(γ)) = κ(h ε) ∏_a κ(e_a Δ̃(γ_a))`.

Multiplying the two comparisons gives the statement.
