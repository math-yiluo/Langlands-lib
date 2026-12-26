# Restriction and regrouping of the lifted root bases

The theorem `leviRootRestriction` proves `LeviRootRestrictionStatement` at
arbitrary universe levels `u` (the Euclidean ambient space `E`) and `v` (the
additive commutative monoid `Y` of summands). It formalizes the combinatorial
and linear algebra part of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.3.10 ("Termes $\rho_J$ et induction"), printed
pp. 297–299: the injection
$\Sigma^{\tilde L}(A_{\tilde R})\to\Sigma^{\tilde G}(A_{\tilde M})$ and the
induced injection $J^{\tilde L}_{\tilde R}\to J^{\tilde G}_{\tilde M}$ under
condition (1) on p. 297, the Levi $\tilde L_\beta$ and the class $J_\beta$
attached to a lift $\beta$ on p. 298, and the regrouping of the double sum
over $\alpha\in J$ and $\beta\in J'_\alpha$ on p. 299.

## Normalization

- Coroots are normalized as on p. 297 by $\langle\beta,\check\beta\rangle=1$.
  The vector `D.b β` is this coroot in $\mathcal A_{\tilde R}^{\tilde G}$
  (`D.aR ⊓ D.aGᗮ`), and `D.f` sends the real character with integer
  coordinates `β` to a positive multiple of `D.b β`. For each `β ∈ D.S`,
  the proof uses `D.realizes` both to place `D.b β` in `D.aR ⊓ D.aGᗮ`
  and to write `D.f (castRoot β)` as a real multiple of `D.b β`. Neither
  positivity of the scalar nor the value of the pairing enters the argument.
- $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$ is
  `descentD D.aG D.aR D.aM L`, that is `GMFamily.dDescent D.aM D.aG D.aR L`,
  the Euclidean coefficient of the addition map
  $\mathcal A^{\tilde M}_{\tilde R}\oplus\mathcal A^{\tilde L}_{\tilde R}
  \to\mathcal A^{\tilde G}_{\tilde R}$. Its nonvanishing is condition (1).
  By `GMFamily.dDescent_ne_zero_iff` it is equivalent to bijectivity of
  `GMFamily.descentProjection D.aM D.aG D.aR L`, the orthogonal projection
  of $\mathcal A^{\tilde L}_{\tilde R}$ (`D.aR ⊓ Lᗮ`) onto
  $\mathcal A^{\tilde G}_{\tilde M}$ (`D.aM ⊓ D.aGᗮ`).
- The classes are integral spans of sets of `D.n` roots that are linearly
  independent over $\mathbb R$, where `D.n` is the dimension of
  $\mathcal A^{\tilde G}_{\tilde M}$. As on p. 297, two root sets are
  equivalent when they span the same $\mathbb Z$-module. Lower roots lie in
  `K → ℤ`, upper roots in `I → ℤ`, and `integralPull D.M` is the restriction
  $r$ of characters. Lattices are compared through the image of the whole
  submodule under $r$.

## The proof

**Levi spaces with nonzero coefficient.** An element `L` of `D.levis` has the
form `liftLevi D.aR D.b B`, the annihilator in `D.aR` of the coroots of some
`B ⊆ D.S`, with nonzero coefficient. Since every coroot is orthogonal to
`D.aG`, we have `D.aG ≤ L ≤ D.aR`, and `GMFamily.dDescent_ne_zero_iff` makes
the projection $V=\mathcal A^{\tilde L}_{\tilde R}\to
\mathcal A^{\tilde G}_{\tilde M}$ bijective (private lemma `components`).

**Injectivity of restriction.** If two real characters `x`, `y` with `D.f x`
and `D.f y` in $V$ have the same real restriction, then `D.kernel` shows that
`D.f (x - y)` projects to zero in $\mathcal A^{\tilde G}_{\tilde M}$.
Injectivity of the projection gives `D.f (x - y) = 0`, and injectivity of
`D.f` gives `x = y` (`inj_real`). Each root of `D.lower L` is realized in
$V$, because `D.f β` is a multiple of `D.b β` and `D.b β` lies in `D.aR` and,
by definition of `D.lower L`, in `Lᗮ` (`mem_real`). The casting map
`castRoot` from integer to real coordinates intertwines `integralPull D.M`
with `pullReal D.M` (`cast_pull`). Hence `integralPull D.M` is injective on
the integral span of `D.lower L` (`inj_lattice`) and on `D.lower L` itself
(`inj_lower`).

**Roots and classes.** A root `β` of `D.lower L` has nonzero restriction,
since otherwise injectivity on the lattice would give `β = 0` and
`D.nonzero` excludes this. So `D.restricts` puts the restriction in `D.T`
(`root_mem`). Restriction preserves linear independence over $\mathbb R$,
because the real restriction is injective on the span in $V$ of the lower
roots (`permitted`). A lower class is the span of a permitted family, and its
image under `integralPull D.M` is the span of the restricted family. That
family is permitted for `D.T`, so the image is an upper class
(`class_mem`). Every class in `D.above L J` lies in the integral span of
`D.lower L`. If two such classes have the same image `J`, then by injectivity
on this span each element of one lies in the other. So `D.above L J` has at
most one element (`above_card`).

**Recovery of the Levi.** Let `B` be a root basis of `D.lower L` at rank
`D.n`, enumerated by an independent family `β`. The span `W` of the coroots
of `B` lies in $V$. It contains the vectors `D.f β i`, which are independent
because `D.f` is injective. They are `D.n` in number, and `D.n` is the
dimension of $V$ by the bijective projection. Hence `W = V`, and
`liftLevi D.aR D.b B`, which is `Wᗮ ⊓ D.aR`, equals `Vᗮ ⊓ D.aR = L` by
`Submodule.orthogonal_inf_orthogonal_inf_of_le` with `L ≤ D.aR`. The
restricted family is permitted for `D.T` and its range is the image of `B`,
so this image is a root basis of `D.T` (`basis_image`). This is the claim of
p. 298 that $\beta$ determines $\tilde L_\beta$ and lies in a class of
$J^{\tilde L_\beta}_{\tilde R}$.

**Lifts of an upper basis.** Let `B` lie in
`rootLifts D.S (integralPull D.M) A` for a root basis `A` of `D.T`.
For each member `α i` of an enumeration of `A`, choose a lift `β i ∈ B`.
Its coroot `D.b (β i)` belongs to the span `W` of the coroots of `B`.
Since `L = liftLevi D.aR D.b B` is `Wᗮ ⊓ D.aR`, every vector in `W`
is orthogonal to `L`. Thus `D.b (β i) ∈ Lᗮ`. Together with `β i ∈ B ⊆ D.S`,
this gives `β i ∈ D.lower L`. The lifts are independent over $\mathbb R$
because their restrictions are. Their range is `B` by
injectivity of restriction on `B`. So `B` is a root basis of the lower roots
of its own Levi (`basis_lift`). The lemma `mem_rootLifts` in
[`LiftWeightProof`](LiftWeightProof.md) unfolds the definition of `rootLifts`.

**Reindexing.** `sum_lifts` writes both sides as sums over dependent pairs
and triples and applies `Finset.sum_bij'`. The pair `(A, B)` goes to
`(liftLevi D.aR D.b B, rootLattice B, B)`. The assumed nonvanishing of the
descent coefficient for all lifts puts this Levi in `D.levis`. `basis_lift`
shows that `rootLattice B` is a lower class with basis `B`. The equality
`rootLattice (B.image r) = (rootLattice B).map r` (`lattice_image`) shows
that it lies over `J`. The triple `(L, J', B)` goes back to
`(B.image r, B)`. Here `basis_image` makes the image an upper basis in `J`,
and `B` is a lift of it because `B ⊆ D.lower L ⊆ D.S` and `r` is injective
on `D.lower L`. The two maps are mutually inverse: the image of a lift is the
basis it lifts, and `basis_image` recovers `L` from `B`. The summand depends
only on `B`, so the identity holds for every additive commutative monoid.
This is the regrouping on p. 299: the lifts with a given Levi $\tilde L$ are
the bases of the unique class $J\in J^{\tilde L}_{\tilde R}$ mapping to $J$,
and there are none if no class maps to $J$.
