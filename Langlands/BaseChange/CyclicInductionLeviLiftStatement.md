# Statement: `κ`-lifts on a block Levi subgroup

Module `Langlands.BaseChange.CyclicInductionLeviLiftStatement`. It defines the blockwise
restriction between block Levi subgroups, the `κ`-orbital integrals of a block Levi subgroup and
the matching of orbital integrals between the two Levi subgroups, and states
`CyclicInductionLeviLiftStatement.{u, v, uV, uW}`. It does not prove the statement.

## Source

Henniart–Herb, *Automorphic induction for GL(n)*, Duke Math. J. 78 (1995), §4.6, printed
p. 150 (source ID `henniart-herb-1995-induction`), prove that `κ`-lifts commute with normalized
parabolic induction by combining the descent of the twisted character to a Levi subgroup
(§4.6, Lemma 2) with the comparison of transfer factors on the Levi subgroup (§4.6, Lemma 1).
Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
645 (2010), 3.7, printed pp. 58–59 (PDF pp. 18–19; source ID
`henniart-lemaire-2010-formules-caracteres-induction-automorphe`), carry this out with the
operators and constants made explicit. On the Levi subgroup the sources use that the character
of `π₁ ⊗ ⋯ ⊗ π_r` twisted by `A₁ ⊗ ⋯ ⊗ A_r` is the product of the twisted characters of the
`π_a`. This statement is that Levi step in the form of distributions and matching orbital
integrals, the form of `IsKappaLift`; it is derived from the sources in the way described in
"Why the statement holds".

## Definitions

Let `E/F` be a finite extension, `b` a basis of `E` over `F` of length `d`, and `B = (m₁, …, m_r)`
a block shape of `m`. Write `M_H = B.Levi E = ∏_a GL_{m_a}(E)` and
`M_G = (scaledBlockShape B d hd).Levi F = ∏_a GL_{m_a d}(F)`.

- `leviRestriction b B hd : M_H →* M_G` applies `restrictionEmbedding b m_a` to the block `a`
  (`leviRestriction_apply`).
- `leviKappaCharacter κ B` is the character `x ↦ κ(det x)` of a block Levi subgroup, with `det x`
  the determinant of the block diagonal matrix `B.leviEmbedding F x`.
- `leviKappaOrbitalIntegral κ B x ν ψ` is `Λ^M_κ(ψ, x) = ∫_{M_x \ M} ψ(y⁻¹ x y) κ(det y) dν(y)`
  (`weightedOrbitalIntegral` for `leviKappaCharacter κ B`) when `κ ∘ det` is trivial on the
  centralizer `M_x` of `x` in `M`, and `0` otherwise, the Levi form of `kappaOrbitalIntegral`
  (Henniart–Herb 3.4).
- `LeviKappaMatchAt b κ σ₀ B hd e μG μH ψ g γ` is the Levi form of `KappaMatchAt`
  (Henniart–Herb 3.6) at `γ ∈ M_H`, with the transfer factor `∏_a Δ_{e_a}(γ_a)`
  (`inductionTransferFactor b κ σ₀ (e a) (γ a)`): for all right invariant Haar measures `μTH` on
  the centralizer of `γ` in `M_H` and `μTG` on the centralizer of `leviRestriction b B hd γ` in
  `M_G` whose images in `M_G` agree, and all quotient measures `νH`, `νG` compatible with
  `μH / μTH` and `μG / μTG`,
  `(∏_a Δ_{e_a}(γ_a)) Λ^{M_G}_κ(ψ, γ) = Λ^{M_H}(g, γ)`.

## The statement

Let `F` (universe `u`, characteristic zero) and `E` (universe `v`) be nonarchimedean local fields,
`E` a finite extension of `F` with its module topology, `σ₀` an `F`-automorphism of `E` of order
`d` with fixed field `F` (`IsCyclicAlgebra σ₀ d`), and `κ` a continuous character of `F^×` with
kernel `N_{E/F}(E^×)`. Let `b` be a basis of `E` over `F`, `B = (m₁, …, m_r)` a block shape of `m`,
and `e_a` nonzero elements of `E` with `σ₀ e_a = (-1)^{m_a(d-1)} e_a`. For each block `a`, let
`τ_a` be an admissible representation of `GL_{m_a}(E)` on a space of universe `uW`, `π_a` an
admissible representation of `GL_{m_a d}(F)` on a space of universe `uV`, `A_a` an operator and
`c_a ∈ ℂ`, such that `π_a` is a `κ`-lift of `τ_a` for the transfer factor defined by `e_a`, with
operator `A_a` and constant `c_a` (`IsKappaLift`).

Give `M_G` and `M_H` their Borel σ-algebras and let `μG`, `μH` be Haar measures on them. Let `ψ` be
a Schwartz–Bruhat function on `M_G` whose nonzero values are at elements with regular semisimple
blocks, and `g` one on `M_H` whose nonzero values are at elements `γ` with every
`restrictionEmbedding b m_a γ_a` regular semisimple. If `LeviKappaMatchAt` holds at every such
`γ ∈ M_H`, then

`tr((π₁ ⊗ ⋯ ⊗ π_r)(ψ) ∘ (A₁ ⊗ ⋯ ⊗ A_r)) = c₁ ⋯ c_r · tr (τ₁ ⊗ ⋯ ⊗ τ_r)(g)`,

where the left side is `twistedDistribution μG` of `blockTensor π` with `leviTensorOperator`
of the `A_a`, and the right side is `Character.distribution μH` of `blockTensor τ`.

The representations are not assumed irreducible.

## Why the statement holds

The statement is not proved in this file. The argument is multilinear algebra on top of the
block `κ`-lifts.

1. *Decomposition.* The support of `ψ` is compact and lies in the open set of elements with
   regular semisimple blocks, so it is covered by finitely many compact open boxes
   `∏_a V_a` inside that set. Hence `ψ = Σ_j ⊗_a ψ_a^j` is a finite sum of pure tensors whose
   factors `ψ_a^j` are supported in the regular semisimple set of `GL_{m_a d}(F)`.
2. *Block transfer.* By Henniart–Herb, Theorem 3.8 (i) (the Library's
   `cyclicInductionRegularTransfer`), each `ψ_a^j` has a matching function `g_a^j` on
   `GL_{m_a}(E)` supported in the elements with regular semisimple restriction. The
   `κ`-lift of the block `a` gives `tr(π_a(ψ_a^j) A_a) = c_a tr τ_a(g_a^j)`.
3. *Products.* The trace of a pure tensor test function in an external tensor product is the
   product of the traces in the factors (the Library's `twistedDistribution_external_piTensor`),
   and the orbital integral of a pure tensor on a product group is the product of the orbital
   integrals of the factors for product measures on the centralizers and quotients (the
   Library's `piTwistedOrbitalIntegral`; the weighted integrals factor in the same way because
   `κ(det y) = ∏_a κ(det y_a)`). So `g' = Σ_j ⊗_a g_a^j` satisfies
   `tr((⊗π_a)(ψ) ∘ (⊗A_a)) = (∏_a c_a) tr (⊗τ_a)(g')`, and `g'` matches `ψ` at every `γ` with
   regular semisimple restricted blocks.
4. *Vanishing.* The function `h = g - g'` has vanishing orbital integrals on `M_H` at all such
   `γ` and is supported in the corresponding open set. Decompose `h = Σ_l ⊗_a h_a^l` as in step 1.
   For each block, the `κ`-lift with the test function `φ = 0` shows that every function on
   `GL_{m_a}(E)` supported in the elements with regular semisimple restriction whose orbital
   integrals vanish there has trace `0` in `τ_a` (because `c_a ≠ 0`). An induction on the number
   of blocks, fixing the points of all blocks but the last and absorbing the trace of the last
   block into the coefficients, turns `Σ_l ∏_a Λ^{H_a}(h_a^l, γ_a) = 0` for all `γ` into
   `Σ_l ∏_a tr τ_a(h_a^l) = 0`, that is, `tr (⊗τ_a)(h) = 0`.

Steps 3 and 4 give the statement. Irreducibility of the `π_a`, `τ_a` or of their tensor products
is never used.
