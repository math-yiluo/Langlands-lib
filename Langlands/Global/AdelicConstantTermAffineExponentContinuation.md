# Affine exponent labels of continued constant terms

Module `Langlands.Global.AdelicConstantTermAffineExponentContinuation`, namespace
`Langlands.Global.StandardParabolicFamily`. It states the proposition
`ConstantTermAffineExponentContinuationStatement fam R`, which continues the exponent labels of
a constant term along a standard \(R\subseteq Q\) from a parameter patch to a meromorphy
domain. The theorem `exists_constantTerm_polynomialOrbit_of_regularAffineLabels` proves it with
the hypotheses as explicit arguments, and `constantTermAffineExponentContinuation` restates this
as a proof of the proposition. The proposition is universe-polymorphic in the universe of `F`
and in the universe of the parameter space `X`.

## Statement

Let `F` be a number field, `G` an affine group scheme over `F`, locally of finite type, with a
standard parabolic family `fam`, and let \(R\le Q\) be standard indices. Assume:

- `K` is a maximal compact subgroup of `G(𝔸)` with the Iwasawa decomposition for the minimal
  standard parabolic;
- `rho : G → GL_N` is a closed immersion (`IsClosedSubgroup rho`) and `hsmooth` says that `G`
  is smooth of relative dimension `d`;
- `E : X → (G(𝔸) → ℂ)` is a family over a complex vector space `X`, and `D ⊆ X`. For every
  `g`, the scalar constant term \(\lambda\mapsto (C_R E(\lambda))(g)\) satisfies
  `IsMeromorphicInCoordinatesOn` with domain `D`. That is, `X` is finite-dimensional, and in
  every complex linear chart the function is meromorphic on all of `X` and holomorphic on the
  open dense set `D`;
- \(L_1,\dots,L_k : X\to X^*(P_R)\otimes\mathbb C\) are complex linear and
  \(c_1,\dots,c_k\) are parameters of \(P_R\). `e : ℂⁿ ≃ X` is a complex linear chart and `W`
  is a nonempty open subset of `ℂⁿ`;
- for every `z ∈ W` with `e z ∈ D`, \(C_R E(e z)=\sum_j v_j\) with each \(v_j\) of
  unnormalized exponent \(L_j(e z)+c_j\) (`HasUnnormalizedExponent`).

Then for every `λ ∈ D` at which `E(λ)` is automorphic along `Q`
(`IsAutomorphicOn hsmooth` for the archimedean part of `K` and `rho`), there are `v_j` and a
degree `m` with \(C_R E(\lambda)=\sum_j v_j\) and each \(v_j\) of polynomial orbit of degree
at most `m` with label \(L_j\lambda+c_j\) (`HasPolynomialOrbit`).

## Proof

The positive split component of \(R\) acts by translation. A term with unnormalized exponent
\(\eta\) lies in the joint generalized eigenspace for \(b\mapsto b^\eta\). For each \(b\), the
function \(\lambda\mapsto b^{L_j\lambda+c_j}\) is entire. The patch `e(W)` meets the open dense
domain `D` in a nonempty open set. So `meromorphicExponentSupport` propagates the support
condition from there to `D`. This result continues finite products of translation differences
and uses the independence of the joint generalized eigenspaces.

At the chosen parameter, `constantTermAutomorphy` and `parabolicHarishChandraFiniteness` give
a finite expansion into components of distinct unnormalized exponents. Positive split characters
distinguish these exponents by `eisensteinPositiveParameters`. Hence every nonzero component has
exponent \(L_j\lambda+c_j\) for some \(j\). The private lemma
`sum_polynomialOrbits_with_labels` assigns each such component to one matching index and sums
the assigned components. This gives an expansion even when labels coincide or the list is empty.
The maximum of the resulting degrees is the bound `m`.

## Source and provenance

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), §6, printed p. 322, continues the exponent support of constant terms
after formula (13). Provenance: derived. The theorem is that continuation step for an arbitrary
fixed affine list. It needs meromorphy of the scalar constant terms themselves. In the
application to relative Eisenstein series, the patch expansion comes from the constant-term
formula in the regular chamber.
