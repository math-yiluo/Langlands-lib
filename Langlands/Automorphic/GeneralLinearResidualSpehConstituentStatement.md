# The local components of the residual spectrum of `GL_n` at the unramified places

The module `Langlands.Automorphic.GeneralLinearResidualSpehConstituentStatement` states the
residual spectrum theorem of Mœglin and Waldspurger as a relation between a noncuspidal
irreducible summand of `L²([GL_{r+1}])` and representations of `GL_{r+1}(F_v)` at almost every
finite place `v`. It defines two auxiliary objects and the proposition.

## Definitions

`spehBlockCharacter F m j`, for `j : Fin m`, is the Hecke character
`HeckeCharacter.normPower F ((m + 1)/2 - (j + 1))`, the power `‖·‖ ^ ((m + 1)/2 - (j + 1))` of
the idele norm. For `j = 0, …, m - 1` the exponents are `(m - 1)/2, (m - 3)/2, …, (1 - m)/2`,
in this order. These are the exponents `s = ((m - 1)/2, …, (1 - m)/2)` of Mœglin–Waldspurger.

`IsResidualSpehLocalConstituent P hmd Q h` takes the following data:

- a subspace `P` of canonical `L²([GL_{r+1}])`;
- `hmd : ∑ j : Fin m, (d + 1) = r + 1`, that is `m (d + 1) = r + 1`, written as the sum of the
  block sizes of the standard block shape with `m` blocks of size `d + 1`;
- an actual cuspidal realization `S` of `GL_{d+1}` with a spectral presentation `Q` (carrier
  universe `uV`);
- the hypothesis `h` that the finite local components of `Q` are irreducible and admissible.

The twist `Q.heckeDeterminantTwist (spehBlockCharacter F m j)` is a spectral presentation of the
twist of `S` by `‖det‖ ^ ((m + 1)/2 - (j + 1))`. Its finite local components are again
irreducible and admissible (`CuspidalSpectralPresentation.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents`).
Write `π_{j,v}` for its local component at `v`, as an object of the correspondence category
(`LocalRealization.padicObject`). The relation holds if there is a finite set `E` of finite
places such that for every finite place `v ∉ E` there is an irreducible admissible
representation `A` of `GL_{r+1}(F_v)` (an `AutomorphicObject`) with three properties:

1. `A` has a nonzero vector fixed by `GL_{r+1}(𝒪_v)`;
2. `A` is a subquotient (`Correspondence.IsSubquotientOf`) of the normalized induced
   representation `i(π_{0,v}, …, π_{m-1,v})` from the standard upper block parabolic
   (`canonicalNormalizedProductInduced`);
3. some injective intertwining map from `A` to `canonicalL2LocalAction F r v`, the restriction
   of the right regular representation of `L²([GL_{r+1}])` to `GL_{r+1}(F_v)`, takes all its
   values in `P`.

The pattern follows `Langlands.Global.IsFiniteInducedConstituent`, with `P` a subspace of `L²`
instead of an automorphic operator subquotient, and with conditions only at almost every place.

## Statement

`GeneralLinearResidualSpehConstituentStatement.{uV}` has the hypotheses of
`GeneralLinearResidualSpehHeckeDataStatement`:

- a number field `F : Type` with compact additive adele quotient;
- a nonzero irreducible closed invariant subspace `P` of canonical `L²([GL_{r+1}])` for
  `canonicalL2RightAction`;
- the condition that `P` is not contained in the full almost-everywhere cuspidal subspace
  `canonicalFullAEL2CuspidalSubmodule`.

It concludes that there are the following data:

- `m > 1` and `d` with `hmd : ∑ j : Fin m, (d + 1) = r + 1`;
- an actual cuspidal realization `S` of `GL_{d+1}` with `CuspidalPairPoles.IsTrivialOnSplitCentre S`;
- a spectral presentation `Q` of `S` with carrier universe `uV` and irreducible admissible
  finite local components (`HasIrreducibleAdmissibleComponents Q`);

such that `IsResidualSpehLocalConstituent P hmd Q h` holds.

## Mathematical source

Mœglin and Waldspurger (Introduction and Théorème) describe the discrete part of `L²` of
`GL(N)` with a fixed unitary central character. A cuspidal datum `(M, V)` with `m` equal blocks
`V_1 = ⋯ = V_m` of size `N_1` defines the induced representation `I(V, s)`, normalized and from
the upper parabolic with Levi `M`. Its blocks are `V_i ⊗ |det|^{s_i}`. For
`s = ((m - 1)/2, …, (1 - m)/2)` it has a unique irreducible quotient `J(V)`. The Théorème says
that the part of the discrete spectrum with such a cuspidal support is the sum of the `J(V)`,
and that the other cuspidal supports contribute nothing. Over a number field this part is
irreducible.

Getz–Hahn, Theorem 10.8.1 and (10.36), state the result for `L²([GL_n])` with the split
centre `A_{GL_n}` divided out. Every irreducible subrepresentation is a Speh representation
`(σ, m)` with `m d = n`, for a cuspidal automorphic representation `σ` of `A_{GL_d} \ GL_d(𝔸_F)`.
The case `m = 1` is `σ` itself, whose space is cuspidal. An irreducible summand `P` that is not
contained in the cuspidal subspace therefore has `m > 1`. In the Library the condition on
`A_{GL_d}` is `IsTrivialOnSplitCentre`, and the rank `d` of the source is `d + 1` here.

The proposition records the following local consequence of `P ≅ J(V)`. By Flath, Theorem 4,
the irreducible unitary representation `P` is a Hilbert restricted tensor product
`⊗̂ P_w` of irreducible unitary representations of the local groups, almost all unramified. Its
`K`-finite module is the restricted tensor product of the local `K_w`-finite modules. These
factors are Harish-Chandra modules at the infinite places and smooth representations at the
finite places. The global induced representation `I(V, s)` is the restricted tensor product of
the local induced representations `I(V_w, s)`. Mœglin–Waldspurger (§I.11, p. 640) define the
local representation `J(π, a, b)` as the image of the normalized intertwining operator for the
longest permutation on the representation induced from `π[b] ⊗ ⋯ ⊗ π[a]`, where `π[x]` is
`g ↦ |det g|^x π(g)` (§I.1, p. 607). In §II.3, p. 647, the local components of the global
representation `J` are these images with `(a, b) = ((1 - m)/2, (m - 1)/2)`, and at almost every
place the normalized operator is the identity on the `K_v`-fixed vector. Hence for almost every
finite `v` the smooth vectors of `P_v` form a spherical irreducible quotient, in particular a
subquotient, of `I(σ_v |det|^{(m-1)/2} ⊗ ⋯ ⊗ σ_v |det|^{(1-m)/2})`. Fix a unit vector `ξ` of
the complementary Hilbert product `⊗̂_{w ≠ v} P_w`. The map `x ↦ x ⊗ ξ` on these smooth
vectors is an injective `GL_{r+1}(F_v)`-equivariant map into `P`. The twist of `σ_v` by
`|det_v|^t` is the local component of the twist of `σ` by `‖det‖^t`, which in the Library is
the local component of the twisted presentation.

The proposition does not assert the identification of `P` with `J(V)`, the uniqueness of
`(σ, m)`, or anything at the places of `E`. Its finite set `E` is existential and contains in
particular the places where `σ` or `P` is ramified.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`, Introduction and Théorème,
  pp. 605–606 (PDF pp. 2–3), with the induced representations `I(π, s)` of §I.1, p. 607
  (PDF p. 4), the local representations `J(π, a, b)` of §I.11, p. 640 (PDF p. 37), and the
  local components of the residual representations in §II.3, p. 647 (PDF p. 44). The paper uses
  a fixed unitary central character.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, §10.8, Theorem 10.8.1 and
  (10.36), pp. 289–290 (PDF pp. 301–302).
- D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations and L-Functions*, Proc. Sympos. Pure Math. 33, part 1, 1979, pp. 179–183.
  `flath-1979-tensor-products`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, Theorem 4, p. 182
  (PDF p. 178 of the volume).
