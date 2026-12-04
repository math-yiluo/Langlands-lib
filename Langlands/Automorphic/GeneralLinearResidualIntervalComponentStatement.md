# Interval spectral components of the residual spectrum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearResidualIntervalComponentStatement` states
`GeneralLinearResidualIntervalComponentStatement` in the namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It supplies no proof.

## Statement

Let `F : Type` be a number field with compact additive adele quotient, and let `P` be a
noncuspidal irreducible closed invariant subspace of canonical `L²([GL_{r+1}])`: irreducible for
`canonicalL2RightAction` and not contained in `canonicalFullAEL2CuspidalSubmodule`. The
proposition asserts the existence of the following data.

- `k > 0` intervals. Interval `i` has length `m i > 0` and block rank `d i + 1`, with
  `∑ m i (d i + 1) = r + 1` and `∑ m i > 1`, so the Levi subgroup `∏ GL_{d i + 1}^{m i}` is proper.
- For each interval, an actual cuspidal realization `S i` of `GL_{d i + 1}` that is trivial on the
  positive split centre, and an actual spectral presentation `Q i` of it (universes `.{0, 0}`).
- An additive Haar measure `dz` on `IntervalCentreSpace m (d + 1)`, the real space of imaginary
  translations of the interval centres that satisfy the central-character equation.
- A continuous linear map `B` from `L²([GL_{r+1}])` to `L²(dz)` with values in `ℓ²(ℕ, ℂ)`.

The conclusions are as follows.

1. `B` is nonzero on `P`, and the kernel of `B` in `P` is invariant under the right action.
2. At every finite place `p` outside the exceptional sets of the `Q i`, there are interval Satake
   parameters `a i : Fin (m i (d i + 1)) → ℂˣ`. The multiset of `a i` is the Speh multiset
   `∑_{j < m i} q_p^{-((m i + 1)/2 − (j + 1))} · α(Q i, p)`, written with
   `HeckeCharacter.normPower` exactly as in `GeneralLinearResidualSpehHeckeDataStatement`.
3. Let `x` be a vector of `P` fixed by `GL_{r+1}(𝒪_p)` on which the standard spherical Hecke
   operators act by the standard scalars of a multiset `t`. Then, for each standard operator, the
   component `B x` satisfies almost everywhere on the centre space
   `scalar(intervalEigenvalues(a, q_p, s)) · (B x)(s) = scalar(t) · (B x)(s)`. Here
   `intervalEigenvalues` translates interval `i` by the unitary character `|det|^{i s_i}`, and
   `q_p` is the residue cardinality.

## Relation to Mœglin–Waldspurger

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22
(1989), 605–674 (`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`), §II.3, pp. 647–649
(PDF pp. 44–46).

- For `p` in the set `𝔭` of interval data of a cuspidal support `(M, V)`, §II.3 introduces the
  representations `I(J_p, z)`, `z ∈ Z(p)`, with a `G(𝔸)`-invariant hermitian form `⟪,⟫`, a measure
  `dz` on `Z(p)` and the map `A_p` sending `φ` to a field `z ↦ (A_p φ)(z) ∈ I(J_p, z)` (p. 648).
  The data `τp`, for `τ` permuting the intervals and increasing on each, form the class `{p}`
  (counted with multiplicities). `L_{p}` is the space of collections `(Φ_p)_{p ∈ {p}}` of
  measurable fields satisfying the compatibility (1) of p. 648, with squared norm
  `∑_{p ∈ {p}} c_p ∫_{Z(p)} ⟪Φ_p(z), Φ_p(z)⟫ dz` (p. 649). The map `A_{p}` sends `φ` to
  `(A_p φ)_{p ∈ {p}}`. Théorème (i) gives `⟨θ_{φ'}, θ_φ⟩ = ∑_{{p}} ⟪A_{p} φ', A_{p} φ⟫`.
  With (ii) and the Corollaire, the joint map identifies the space `L²_{(M,V)}` of the cuspidal
  support isometrically with the orthogonal sum `⊕_{{p}} L_{p}` of the class spaces. A single
  class component, or a single representative coordinate, can have a kernel on `L²_{(M,V)}`.
  For example, two copies of one unitary character of `GL₁` give a class with one interval of
  length two and a class with two intervals of length one, and each class projection kills the
  other class space.
- Construction of `B`. `P` is not contained in the closed cuspidal subspace. By Langlands'
  decomposition along cuspidal supports, the orthogonal complement of that subspace is the
  orthogonal sum of the spaces `L²_{(M,V)}` with `M` a proper Levi subgroup. So the orthogonal
  projection of `P` to one such summand is nonzero. Its image under the isometry of the
  Corollaire is nonzero, so some class projection is nonzero on `P`. For some vector of `P`
  some representative coordinate `Φ_p` of the image is then nonzero. Let `B` send `y` to the
  coordinate `Φ_p` of the class component of the image of the projection of `y`. The weighted
  norm bounds each coordinate, `c_p ‖Φ_p‖² ≤ ‖Φ‖²`, so `B` is continuous. The projections are
  `G(𝔸)`-equivariant and `G(𝔸)` acts on the fields pointwise through the representations
  `I(J_p, z)`. Hence `B y = 0` implies `B(g y) = 0`, which gives the invariant kernel in `P`.
- At a place where all data are unramified, `N(w_p, s)` is the identity on the spherical vector
  (p. 647). The spherical vector of `I(J_p, z)` carries the translated Speh parameters of the
  intervals. The coordinate map commutes with the spherical Hecke operators acting pointwise
  on the fields, so the eigenvalue equation of a spherical eigenvector `x` transfers to `B x`
  as stated.
- The fields of the completed fibres form a measurable field of separable Hilbert spaces over
  `Z(p)`. On each of countably many measurable pieces of `Z(p)` it is isomorphic to a constant
  field. Embedding each constant fibre isometrically into `ℓ²(ℕ, ℂ)` gives the stated value
  space. This embedding is isometric fibrewise, so it changes neither the kernel nor the Hecke
  equations.

The statement records the consequences of §II.3 that are used at unramified places. The module
`Langlands.Automorphic.GeneralLinearResidualIntervalComponentReduction` derives
`GeneralLinearResidualSpehDatumStatement` from it.
